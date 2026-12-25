-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Launch.Wind
public import OAI.NumberTheory.EllipticRank.XTR.Play.Build
public import OAI.NumberTheory.EllipticRank.XTR.Play.First

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096
open HX.Obj Tally

open Dither

namespace Stock

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C} {V : C.Obj}
variable {T : NSA.Obj.{0}} [HFinite T] [Testable T] [Nonempty T]
    {pos : 0 < V.dim} (z : Stock T pos)

open Gain

open Classical in
def readSign (s : Bit) (r : Reads) := if s = plus then r else oppSet r
theorem legal_readSign : Legal readSign := by unfold readSign; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → NSA.Obj.El Bit) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El
                                                (↑J_1 ⟶ᵢ ↑J)) (x_1 : NSA.Obj.El ↑J_1 → NSA.Obj.El Reads) (a : Plot x_1) => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J_1) (legal_auto Bit J_1)) (Plot.app
                                                (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))
                                                (legal_auto plus J_1)) ‹Plot x_1› (Transfer.Prog.plot_read { ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2 // Finite ρ.1.2 } (fun
  (ρ : { ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2 // Finite ρ.1.2 }) => Finset ρ.1.1.2) (fun (ρ : { ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2 // Finite ρ.1.2 }) => Set.Finite.toFinset (oppSet._proof_1 ρ))
  (Transfer.Prog.plot_assumeProof ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) => Finite ρ.1.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) =>
  Finset ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty Pairing) J_1) ‹Plot x_1›)))
@[simp] theorem readSign_plus (r) : readSign plus r = r := by simp [readSign]
@[simp] theorem readSign_minus (r) : readSign minus r = oppSet r := by simp [readSign]
theorem readSign_rev (s r) : readSign (rev s) r = oppSet (readSign s r) := by
  rcases signs s with rfl|rfl <;> simp

/-- Base waves: positive reads r; negative reads complement. -/
def call (r : Reads) (s : Bit) := z.horn (readSign s r) s

theorem seed : ∃ d : Deck z.tray.lab, d.base = z.call ∧ d.Box rawRad := by
  apply Deck.seed z.hornBay z.call (by unfold call; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (legal_horn z J_1) (Plot.app (Plot.app (legal_readSign J_1) ‹Plot x_1›) (Plot.app
                                         (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) ‹Plot x_1›) (fun r s => z.tune_box _ _)
  intro r s
  unfold call; rw [readSign_rev]
  exact ⟨z.horn_beam .., z.tune_whole .., z.tune_whole ..⟩

abbrev fade := Q 506000002

open Notch in
set_option maxHeartbeats 4000000 in
private theorem shadow (x : ℝˢ) (j : ℕˢ) :
    (x - K⁻¹ * chop (hfloor (K*(x + jog j)))) ^ 2 ≤
      max (x-fade) 0 ^ 2 + max (-fade-x) 0 ^ 2 + K⁻¹ ^ 2 := by
  let u := K⁻¹ * (hfloor (K*(x+jog j)):ℝˢ)
  have d := Notch.pos (K*(x+jog j))
  have k : 0 < K := by (set_option backward.isDefEq.respectTransparency false in
                        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                        have q4 := Tropic.Op.ltNot q3 (Tropic.Step.zero q3) (Q 507000000)
                        have q5 := @Iff.mpr (0 < K) (¬Tropic.Good q3 true true (Q 507000000)) q4 (@Iff.mp _ _ q4 (@And.left _ _ (@Q_large _)))
                        exact Classical.byContradiction (fun (q1 : ¬0 < K) => q1 q5))
  have p : u ≤ x+jog j := by unfold u; rw [ inv_mul_le_iff₀ k]; exact d.1
  have q : x+jog j ≤ u + K⁻¹ := by
    rw [show K⁻¹ = K⁻¹ * 1 by ring]; unfold u
    rw [← mul_add, le_inv_mul_iff₀ k]; exact d.2.le
  rw [chop,mul_min_of_nonneg _ _ (by (set_option backward.isDefEq.respectTransparency false in
                                      have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let qq4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                                      have qq5 := Tropic.Op.ltNot qq4 (Tropic.Step.zero qq4) (Q 507000000)
                                      have qq7 := fun (qq2 : ¬Tropic.Good qq4 true false K⁻¹) => @Iff.mp (0 < Q 507000000) (¬Tropic.Good qq4 true true (Q 507000000)) qq5 (@And.left _ _ (@Q_large _)) (@Iff.mp _ _
                                        (@Tropic.Step.inv_good qq4 _ _ rfl _ _) (@Tropic.Step.sign_cover qq4 _ qq2))
                                      have qq8 := fun (qq1 : ¬0 ≤ K⁻¹) => qq1 (Classical.byContradiction qq7)
                                      exact Classical.byContradiction qq8)),mul_max_of_nonneg _ _ (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                       have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                       let qq4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                                                                                                       have qq5 := Tropic.Op.ltNot qq4 (Tropic.Step.zero qq4) (Q 507000000)
                                                                                                       have qq7 := fun (qq2 : ¬Tropic.Good qq4 true false K⁻¹) => @Iff.mp (0 < Q 507000000) (¬Tropic.Good qq4 true true (Q 507000000)) qq5
                                                                                                         (@And.left _ _ (@Q_large _)) (@Iff.mp _ _ (@Tropic.Step.inv_good qq4 _ _ rfl _ _) (@Tropic.Step.sign_cover qq4 _ qq2))
                                                                                                       have qq8 := fun (qq1 : ¬0 ≤ K⁻¹) => qq1 (Classical.byContradiction qq7)
                                                                                                       exact Classical.byContradiction qq8)),mul_neg]
  change (x - min _ (max u _)) ^ 2 ≤ _
  have g : fade ≤ K⁻¹ * rawRad := by (set_option backward.isDefEq.respectTransparency false in
                                      let qq2 := fixed ℝ
                                      let qq3 := K⁻¹
                                      let qq4 := qq3 * hintCast rawRad
                                      have qq6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let qq7 : Tropic.Kit := { K := NSA.Obj.El qq2, field := instFieldHy, order := instLinearOrderHy, strict := qq6 }
                                      let qq8 := Tropic.Step.one qq7
                                      have qq10 := fun (qq5 : Tropic.Good qq7 false false qq8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true qq5)
                                      let qq11 := Q 506000002
                                      let qq12 := Q 507000000
                                      let qq13 := Q 507100000
                                      let qq14 := Tropic.Op.mul qq7 qq3 qq13
                                      let qq15 : (Tropic.Basis qq7) := { base := 17, env := Tropic.fork qq7 3 (Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq8) fun h => qq11) (Tropic.fork qq7 2 (fun h => Tropic.Step.cost qq7 qq11)
                                                                           fun h => qq12)) (Tropic.fork qq7 5 (Tropic.fork qq7 4 (fun h => Tropic.Step.cost qq7 qq12) fun h => qq13) (Tropic.fork qq7 6 (fun h => qq3) fun h => qq14)) }
                                      have qq16 := Tropic.spot_intro qq7 qq15 2 (Tropic.Step.cost qq7 qq11) 17 rfl rfl
                                      let qq17 := Tropic.Step.two qq7
                                      let qq18 := Tropic.Mag.join qq7 (Tropic.Mag.join qq7 qq17 qq11) qq12
                                      have qq19 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark qq7 qq18)
                                      have qq20 := Tropic.Mag.marked _ _ _ _ _ qq16 (Tropic.Mag.rightMark _ _ _ _ qq19)
                                      let qq22 := Tropic.Step.zero qq7
                                      have qq24 := fun (qq21 : Tropic.Good qq7 false false qq11) => @Iff.mp (0 < qq11) (¬Tropic.Good qq7 true true qq11) (Tropic.Op.ltNot qq7 qq22 qq11) (@And.left _ _ (@Q_large _))
                                        (Tropic.Step.of_zero qq7 qq11 true qq21)
                                      have qq25 := Tropic.Mag.weak _ _ _ qq17 _ _ (Tropic.spot_intro qq7 qq15 1 qq11 17 rfl rfl) _ _ qq16 (Tropic.Step.cost_lb qq7 qq11) qq24 (Tropic.Mag.leftMark _ _ _ _ qq19)
                                      have qq26 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq7 _ _ _ (@Tropic.Mag.ofOne qq7 _ _ (@Tropic.spot_intro qq7 _ 0 qq8 17 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ qq20 _ qq25)
                                      have qq27 := @Iff.mp _ (¬Tropic.Cmp qq7 qq17 qq11 qq8) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                      have qq28 := Tropic.checked qq7 qq15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                        (Nat.pow 17 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 17 1))))))) 17 rfl rfl
                                      have qq29 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq15 0 qq8 17 rfl rfl) _ _ (Tropic.spot_intro qq7 qq15 1 qq11 17 rfl rfl) qq27 qq10 _ qq26 qq28
                                      have qq30 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq7 qq15 0 qq8 17 rfl rfl)
                                      have qq31 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq7 qq15 4 _ 17 rfl rfl) (@Tropic.Mag.rightMark qq7 qq18 _ qq12 (Tropic.Mag.rootMark qq7 qq18))
                                      have qq32 := @Nat.le_of_ble_eq_true (Nat.succ 506000002) 507000000 rfl
                                      have qq33 := @Iff.mp _ (¬Tropic.Cmp qq7 qq11 qq12 qq8) (@Iff.refl _) (Q_gap qq32)
                                      have qq34 := Tropic.spot_intro qq7 qq15 4 (Tropic.Step.cost qq7 qq12) 17 rfl rfl
                                      have qq35 := Tropic.Mag.weak _ _ _ qq17 _ _ (Tropic.spot_intro qq7 qq15 3 qq12 17 rfl rfl) _ _ qq34 (Tropic.Step.cost_lb qq7 qq12) (Tropic.Step.cmp_z _ _ _ _ qq33) (Tropic.Mag.leftMark _ _ _ _ qq19)
                                      have qq36 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq18 _ qq30) _ (Tropic.Mag.plus _ _ _ _ qq31 _ qq35)
                                      have qq37 := Tropic.checked qq7 qq15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                        (Nat.pow 17 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 17 3))))))) 17 rfl rfl
                                      have qq38 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq15 0 qq8 17 rfl rfl) _ _ (Tropic.spot_intro qq7 qq15 3 qq12 17 rfl rfl) qq33 qq10 _ qq36 qq37
                                      have qq39 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro qq7 qq15 3 qq12 17 rfl rfl) _ _ (Tropic.spot_intro qq7 qq15 6 qq3 17 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ qq33)
                                      have qq40 := Tropic.Mag.plus qq7 qq15 qq18 (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Mag.ofUnit _ _ qq18 _ qq30) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 6)))
                                        (Tropic.Mag.ofUnit _ _ qq18 _ qq39)
                                      have qq41 := Tropic.Mag.plus _ _ _ _ qq40 _ (Tropic.Mag.plus _ _ _ _ qq20 _ qq25)
                                      have qq44 := fun (qq42 : Tropic.Good qq7 false false qq3) => Tropic.Step.cmp_z _ _ _ _ qq33 (@Iff.mp _ _ (@Tropic.Step.inv_good qq7 qq12 qq3 rfl _ _) qq42)
                                      have qq45 := @Nat.le_of_ble_eq_true (Nat.succ 507000000) 507100000 rfl
                                      have qq46 := @Iff.mp _ (¬Tropic.Cmp qq7 qq12 qq13 qq8) (@Iff.refl _) (Q_gap qq45)
                                      have qq47 := Tropic.Step.prod_nz qq7 qq3 qq13 qq14 rfl qq44 (Tropic.Step.cmp_z _ _ _ _ qq46)
                                      have qq48 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq7 qq15 6 qq3 17 rfl rfl) _ _ (Tropic.spot_intro qq7 qq15 5 qq13 17 rfl rfl) _ _ (Tropic.spot_intro qq7 qq15 7 qq14 17 rfl rfl) (@Eq.refl
                                        (NSA.Obj.El qq2) qq14) qq47
                                      have qq49 := Tropic.Mag.ofUnit _ _ qq18 _ (Tropic.Mag.negUnit _ _ _ qq48)
                                      have qq53 := fun (qq51 : ¬Tropic.Good qq7 true false qq3) => @Iff.mp (0 < qq12) (¬Tropic.Good qq7 true true qq12) (Tropic.Op.ltNot qq7 qq22 qq12) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _
                                        (@Tropic.Step.inv_good qq7 qq12 qq3 rfl _ _) (@Tropic.Step.sign_cover qq7 qq3 qq51))
                                      have qq56 := fun (qq54 : ¬Tropic.Good qq7 true false qq13) => @Iff.mp (0 < qq13) (¬Tropic.Good qq7 true true qq13) (Tropic.Op.ltNot qq7 qq22 qq13) (@And.left _ _ (@Q_large _))
                                        (Tropic.Step.sign_cover _ _ qq54)
                                      have qq57 := Tropic.Step.prod_sign _ _ _ qq14 rfl _ _ (Classical.byContradiction qq53) (Classical.byContradiction qq56)
                                      let qq58 : (Hy ℝ) := hintCast (hnatCast (QN 507100000))
                                      let qq59 : (Hy ℝ) := hnatCast (QN 507100000)
                                      have qq60 := Tropic.Op.aliasEq qq7 qq58 qq59 (Cash.NSARules.int_nat (QN 507100000))
                                      let qq61 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq7) qq59 1 (@Cash.Proof.eps (NSA.Obj.El qq2) (Tropic.X.NF.setup qq7))
                                      have qq62 := @Cash.Proof.epsL (NSA.Obj.El qq2) (Tropic.X.NF.setup qq7) qq61
                                      have qq63 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq62 (@Eq.refl Bool true)
                                      let qq64 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq61
                                      have qq65 := Tropic.X.NF.scale qq7 qq59 qq58 qq64 qq64 0 1 0 0 (@Eq.refl Bool true) qq60 (Tropic.X.NF.atom qq7 qq59) qq63
                                      have qq66 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq7) qq3 _ _ _ 1 qq62
                                      have qq67 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq66 (@Eq.refl Bool true)
                                      let qq68 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq7) qq3 1 qq61
                                      let qq69 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq68
                                      have qq70 := Tropic.X.NF.mul qq7 qq3 qq58 qq4 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq7) qq3 1 (@Cash.Proof.eps
                                        (NSA.Obj.El qq2) (Tropic.X.NF.setup qq7)))) qq64 qq69 (@Eq.refl (NSA.Obj.El qq2) qq4) (Tropic.X.NF.atom qq7 qq3) qq65 qq67
                                      have qq71 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq7) qq68 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      let qq72 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq7) qq11 1 (@Cash.Proof.eps (NSA.Obj.El qq2) (Tropic.X.NF.setup qq7))
                                      let qq73 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq72
                                      have qq74 := @Cash.Proof.azl (NSA.Obj.El qq2) (Tropic.X.NF.setup qq7) qq73
                                      have qq75 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq71 qq74
                                      have qq76 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq7 qq11 qq4) (Tropic.X.NF.atom qq7 qq11) qq70 qq75
                                      let qq81 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq7) qq13 1 (@Cash.Proof.eps (NSA.Obj.El qq2) (Tropic.X.NF.setup qq7))
                                      have qq82 := @Cash.Proof.epsL (NSA.Obj.El qq2) (Tropic.X.NF.setup qq7) qq81
                                      have qq83 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq7) qq3 _ _ _ 1 qq82
                                      have qq84 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq83 rfl
                                      let qq85 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq7) qq3 1 qq81
                                      let qq86 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq85
                                      have qq87 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq7) qq86 qq69
                                      have qq88 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ qq84 qq67 qq87
                                      let qq89 := Tropic.Op.mul qq7 qq3 (Tropic.Op.sub qq7 qq59 qq13)
                                      have qq90 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq7) qq81 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have qq91 := @Cash.Proof.azl (NSA.Obj.El qq2) (Tropic.X.NF.setup qq7) qq64
                                      let qq92 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq81
                                      have qq93 := @Cash.Proof.left0 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq81) qq64 qq92 (@Cash.Proof.z (NSA.Obj.El qq2)
                                        (Tropic.X.NF.setup qq7)) qq64 qq90 qq91
                                      have qq94 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq7 qq59 qq13) (Tropic.X.NF.atom qq7 qq59) (Tropic.X.NF.atom qq7 qq13) qq93
                                      have qq95 := Tropic.X.NF.mul _ qq3 _ qq89 _ _ _ (@Eq.refl (NSA.Obj.El qq2) qq89) (Tropic.X.NF.atom qq7 qq3) qq94 qq88
                                      have qq96 := Tropic.Step.of_zero _ _ false (@Tropic.Step.prod_right qq7 qq3 _ qq89 (@Eq.refl (NSA.Obj.El qq2) qq89) (@Iff.mp _ _ (@Tropic.Op.eqSub qq7 qq59 qq13) (@QN_cast _)))
                                      have qq97 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq7) qq86 qq73
                                      have qq98 := @Cash.Proof.right1 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq7) qq86 qq69 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq7)
                                        (⟨0, 1, 0⟩) qq68) qq73) qq73 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq7) qq86 qq73) qq75 qq97
                                      have qq101 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq7) qq72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      let qq102 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq72
                                      have qq104 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq7) qq72 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have qq105 := @Cash.Proof.azr (NSA.Obj.El qq2) (Tropic.X.NF.setup qq7) qq86
                                      have qq106 := @Cash.Proof.right1 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq7) qq86 qq73 qq102 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq7)) qq86 qq104 qq105
                                      have qq107 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq7) qq85 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have qq108 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq83 rfl
                                      have qq109 := Tropic.X.NF.mul qq7 qq3 qq13 qq14 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq7) qq3 1 (@Cash.Proof.eps
                                        (NSA.Obj.El qq2) (Tropic.X.NF.setup qq7)))) qq92 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq85) (@Eq.refl (NSA.Obj.El qq2) qq14) (Tropic.X.NF.atom qq7 qq3)
                                        (Tropic.X.NF.atom qq7 qq13) qq108
                                      have qq115 := Tropic.checked qq7 qq15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 17 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 17 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 17 7)))))))) 17 rfl rfl
                                      have qq118 := fun (qq1 : ¬fade ≤ qq4) => have qq79 := (fun (qq77 : ¬Tropic.Good qq7 true false (Tropic.Op.sub qq7 qq11 qq4)) => qq1 (@Iff.mpr _ _ (@Tropic.Op.leSub qq7 qq11 qq4)
                                        (@Tropic.Step.sign_cover qq7 _ qq77)) :); have qq80 := (Tropic.X.D.good _ _ qq14 _ _ _ qq76 (Classical.byContradiction qq79) :); have qq99 := (Tropic.X.D.plus _ _ _ _ _ _ qq80
                                        (Tropic.X.D.good _ _ qq14 _ _ _ qq95 qq96) qq98 :); have qq112 := (fun (qq50 : ¬Tropic.Cmp qq7 qq17 qq14 qq11) => have qq100 := (Tropic.X.D.small qq7 true qq14 true qq11 qq73
                                        (Tropic.X.NF.atom qq7 qq11) qq50 :); have qq103 := (Tropic.X.D.negate qq7 true qq14 qq73 qq102 qq100 qq101 :); have qq110 := (Tropic.X.D.doneNeg _ _ _ _ _
                                        (Tropic.X.D.plus _ _ _ _ _ _ qq103 qq99 qq106) qq109 qq107 :); (Tropic.Step.prod_nz qq7 qq3 qq13 qq14 (@Eq.refl (NSA.Obj.El qq2) qq14) qq44 (Tropic.Step.cmp_z _ _ _ _ qq46)
                                        (Tropic.Step.sign_zero _ _ qq57 qq110) :) :); have qq113 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq15 7 qq14 17 rfl rfl) _ _ (Tropic.spot_intro qq7 qq15 1 qq11 17 rfl rfl)
                                        (Classical.byContradiction qq112) qq47 (Tropic.Mag.leftMark _ _ _ _ qq19) :); have qq114 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq31 _ qq35) _ (Tropic.Mag.plus _ _ _ _ qq49 _ qq113) :);
                                        have qq116 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq15 0 qq8 17 rfl rfl) _ _ (Tropic.spot_intro qq7 qq15 5 qq13 17 rfl rfl) qq46 qq10 _
                                        (Tropic.Mag.plus _ _ _ _ qq41 _ qq114) qq115 :); have qq117 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq29 qq38) qq116 :); (Tropic.Mag.finish _ _ qq117 :)
                                      exact Classical.byContradiction qq118)
  have m : |x-u| ≤ K⁻¹ := by (set_option backward.isDefEq.respectTransparency false in
                              have qq2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let qq3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 }
                              let qq4 := Tropic.Op.sub qq3 |x - u| K⁻¹
                              let qq5 : (Tropic.Basis qq3) := { base := 27, env := Tropic.fork qq3 7 (Tropic.fork qq3 3 (Tropic.fork qq3 1 (Tropic.fork qq3 0 (fun h => x - u) fun h => u) (Tropic.fork qq3 2 (fun h => x) fun h =>
                                                                  Tropic.Op.sub qq3 |x - u| (x - u))) (Tropic.fork qq3 5 (Tropic.fork qq3 4 (fun h => |x - u|) fun h => qq4) (Tropic.fork qq3 6 (fun h => K⁻¹) fun h => jog j)))
                                                                  (Tropic.fork qq3 11 (Tropic.fork qq3 9 (Tropic.fork qq3 8 (fun h => x + jog j) fun h => u + K⁻¹) (Tropic.fork qq3 10 (fun h => Tropic.Op.sub qq3 (x + jog j) (u + K⁻¹))
                                fun h => Tropic.Op.neg qq3 (x - u))) (Tropic.fork qq3 13 (Tropic.fork qq3 12 (fun h => Tropic.Step.zero qq3) fun h => Tropic.Op.sub qq3 |x - u| (Tropic.Op.neg qq3 (x - u))) (Tropic.fork qq3 14 (fun h =>
                                Tropic.Op.sub qq3 u (x + jog j)) fun h => Tropic.Op.sub qq3 (jog j) K⁻¹))) }
                              have qq6 := Tropic.spot_intro qq3 qq5 3 (Tropic.Op.sub qq3 |x - u| (x - u)) 27 rfl rfl
                              have qq7 := Tropic.Lin.radd _ _ _ _ qq6 _ _ (Tropic.spot_intro qq3 qq5 0 (x - u) 27 rfl rfl) _ _ (Tropic.spot_intro qq3 qq5 4 (|x - u|) 27 rfl rfl) (Tropic.Op.subRow qq3 (|x - u|) (x - u))
                              have qq8 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq3 qq5 5 qq4 27 rfl rfl) _ _ (Tropic.spot_intro qq3 qq5 6 (K⁻¹) 27 rfl rfl) _ _ (Tropic.spot_intro qq3 qq5 4 (|x - u|) 27 rfl rfl) (Tropic.Op.subRow qq3
                                (|x - u|) (K⁻¹))
                              have qq9 := Tropic.Lin.rzPlus _ _ _ qq7 _ (Tropic.Lin.rzNeg _ _ _ qq8)
                              have qq10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq3 qq5 0 (x - u) 27 rfl rfl) _ _ (Tropic.spot_intro qq3 qq5 1 u 27 rfl rfl) _ _ (Tropic.spot_intro qq3 qq5 2 x 27 rfl rfl) (Tropic.Op.subRow qq3 x u)
                              have qq11 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq10) _ qq9
                              have qq12 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq3 qq5 _ (@Tropic.Lin.radd qq3 qq5 x _ (Tropic.spot_intro qq3 qq5 2 x 27 rfl rfl) _ _ (@Tropic.spot_intro qq3 qq5 7 _ 27 rfl rfl) _ _
                                (@Tropic.spot_intro qq3 qq5 8 _ 27 rfl rfl) rfl)) _ (@Tropic.Lin.rzPlus qq3 qq5 _ (@Tropic.Lin.radd qq3 qq5 u _ (Tropic.spot_intro qq3 qq5 1 u 27 rfl rfl) _ _ (Tropic.spot_intro qq3 qq5 6
                                (K⁻¹) 27 rfl rfl) _ _ (@Tropic.spot_intro qq3 qq5 9 _ 27 rfl rfl) rfl) _ (@Tropic.Lin.radd qq3 qq5 _ _ (@Tropic.spot_intro qq3 qq5 10 _ 27 rfl rfl) _ _ (@Tropic.spot_intro qq3 qq5 9 _ 27 rfl rfl) _ _
                                (@Tropic.spot_intro qq3 qq5 8 _ 27 rfl rfl) (@Tropic.Op.subRow qq3 _ _)))
                              have qq13 := Tropic.Lin.ofZero _ _ true qq4 _ (Tropic.Lin.rzPlus _ _ _ qq11 _ qq12)
                              have qq15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq3 qq5 _ (@Tropic.Lin.radd qq3 qq5 _ _ (@Tropic.spot_intro qq3 qq5 11 _ 27 rfl rfl) _ _ (Tropic.spot_intro qq3 qq5 0 (x - u) 27 rfl rfl) _ _
                                (@Tropic.spot_intro qq3 qq5 12 _ 27 rfl rfl) (@Tropic.Op.negRow qq3 _))) _ (@Tropic.Lin.radd qq3 qq5 _ _ (@Tropic.spot_intro qq3 qq5 13 _ 27 rfl rfl) _ _ (@Tropic.spot_intro qq3 qq5 11 _ 27 rfl rfl) _ _
                                (Tropic.spot_intro qq3 qq5 4 (|x - u|) 27 rfl rfl) (@Tropic.Op.subRow qq3 _ _))
                              have qq16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus qq3 qq5 _ (Tropic.Lin.rzNeg _ _ _ qq8) _ (@Tropic.Lin.radd qq3 qq5 x _ (Tropic.spot_intro qq3 qq5 2 x 27 rfl rfl) _ _
                                (@Tropic.spot_intro qq3 qq5 7 _ 27 rfl rfl) _ _ (@Tropic.spot_intro qq3 qq5 8 _ 27 rfl rfl) rfl)) _ (@Tropic.Lin.rzPlus qq3 qq5 _ (@Tropic.Lin.radd qq3 qq5 _ _ (@Tropic.spot_intro qq3 qq5 14 _ 27 rfl rfl) _ _
                                (@Tropic.spot_intro qq3 qq5 8 _ 27 rfl rfl) u _ (Tropic.spot_intro qq3 qq5 1 u 27 rfl rfl) (@Tropic.Op.subRow qq3 u _)) _ (@Tropic.Lin.radd qq3 qq5 _ _ (@Tropic.spot_intro qq3 qq5 15 _ 27 rfl rfl) _ _
                                (Tropic.spot_intro qq3 qq5 6 (K⁻¹) 27 rfl rfl) _ _ (@Tropic.spot_intro qq3 qq5 7 _ 27 rfl rfl) (@Tropic.Op.subRow qq3 _ _)))
                              have qq17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq10 _ qq15) _ qq16
                              have qq18 := Tropic.spot_intro qq3 qq5 12 (Tropic.Step.zero qq3) 27 rfl rfl
                              have qq19 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero qq3)
                              have qq20 := Tropic.Lin.ofGood _ _ _ qq4 _ _ _ qq18 (Tropic.Step.of_zero _ _ true qq19)
                              have qq21 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq4 _ qq17) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) qq20
                              have qq22 := Tropic.spot_intro qq3 qq5 15 (Tropic.Op.sub qq3 (jog j) K⁻¹) 27 rfl rfl
                              have qq23 := @Iff.mp _ (Tropic.Good qq3 true true (Tropic.Op.sub qq3 (jog j) K⁻¹)) (Tropic.Op.leSub qq3 (jog j) (K⁻¹)) (And.right (jog_range j))
                              have qq24 := Tropic.spot_intro qq3 qq5 14 (Tropic.Op.sub qq3 u (x + jog j)) 27 rfl rfl
                              have qq25 := @Iff.mp _ (Tropic.Good qq3 true true (Tropic.Op.sub qq3 u (x + jog j))) (Tropic.Op.leSub qq3 u (x + jog j)) p
                              have qq26 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Lin.ofGood _ _ _ qq4 _ _ _ qq24 qq25) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15)))
                                (Tropic.Lin.ofGood _ _ _ qq4 _ _ _ qq22 qq23)
                              have qq27 := Tropic.spot_intro qq3 qq5 13 (Tropic.Op.sub qq3 |x - u| (Tropic.Op.neg qq3 (x - u))) 27 rfl rfl
                              have qq38 := Tropic.Lin.ofGood _ _ true qq4 false _ _ (Tropic.spot_intro qq3 qq5 7 (jog j) 27 rfl rfl) (And.left (jog_range j))
                              have qq39 := Tropic.spot_intro qq3 qq5 10 (Tropic.Op.sub qq3 (x + jog j) (u + K⁻¹)) 27 rfl rfl
                              have qq40 := @Iff.mp _ (Tropic.Good qq3 true true (Tropic.Op.sub qq3 (x + jog j) (u + K⁻¹))) (Tropic.Op.leSub qq3 (x + jog j) (u + K⁻¹)) q
                              have qq41 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 7)) qq38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Lin.ofGood _ _ _ qq4 _ _ _ qq39 qq40)
                              have qq43 := fun (qq1 : ¬|x - u| ≤ K⁻¹) => have qq33 := (fun (qq31 : Tropic.Good qq3 true true qq4) => qq1 (@Iff.mpr _ _ (@Tropic.Op.leSub qq3 _ _) qq31) :); have qq35 := (fun
                                (qq14 : ¬Tropic.Good qq3 false false (Tropic.Op.sub qq3 |x - u| (x - u))) => have qq28 := (Tropic.Op.maxComp qq3 (x - u) (Tropic.Op.neg qq3 (x - u)) qq14 :); have qq29 := (Tropic.Step.of_zero _
                                (Tropic.Op.sub qq3 |x - u| (Tropic.Op.neg qq3 (x - u))) true qq28 :); have qq30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13)))
                                (Tropic.Lin.ofGood _ _ _ qq4 _ _ _ qq27 qq29) _ qq26 :); (Tropic.Lin.finish qq3 qq5 true qq4 true (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.spot_intro qq3 qq5 5 qq4 27 rfl rfl) (Tropic.Pack.plus
                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 27 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))))) (Tropic.Pack.plus
                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))))
                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 14)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                (Nat.pow 27 15)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15)))))) (Tropic.Lin.plus _ _ _ _ _ qq21 _ qq30) 0
                                (@Tropic.checked qq3 qq5 _ 27 rfl rfl) qq33 :) :); have qq36 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction qq35) :); have qq37 := (Tropic.Lin.plus _ _ _ _ _ qq13 (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Lin.ofGood _ _ _ qq4 _ _ _ qq6 qq36) :);
                                (Tropic.Lin.finish qq3 qq5 true qq4 true (Tropic.Pack.spot (Nat.pow 27 5)) (@Tropic.spot_intro _ _ 5 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 27 1)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot
                                   (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 27 10))))) (Tropic.Lin.plus _ _ _ _ _ qq37 _ qq41) 0 (@Tropic.checked qq3 qq5 _ 27 rfl rfl) qq33 :)
                              exact Classical.byContradiction qq43)
  exact (show ∀ x u b k c : ℝˢ, b ≤ c → |x-u| ≤ k →
      (x - min c (max u (-c)))^2 ≤ max (x-b) 0 ^ 2 + max (-b-x) 0 ^ 2 + k^2 by
        intros; (set_option backward.isDefEq.respectTransparency false in
                 rename_i qqi1 qqi2 qqi3 qqi4 qqi5 qqi6 qqi7
                 let qq2 := fixed ℝ
                 let qq3 := max qqi2 (-qqi5)
                 let qq4 := min qqi5 qq3
                 let qq5 := qqi1 - qq4
                 let qq6 := qq5 ^ 2
                 let qq7 := max (qqi1 - qqi3) 0
                 let qq8 := qq7 ^ 2
                 let qq9 := -qqi3 - qqi1
                 let qq10 := max qq9 0
                 let qq11 := qq10 ^ 2
                 let qq12 := qq8 + qq11
                 let qq13 := qqi4 ^ 2
                 let qq14 := qq12 + qq13
                 have qq15 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                 let qq16 : Tropic.Kit := { K := NSA.Obj.El qq2, field := instFieldHy, order := instLinearOrderHy, strict := qq15 }
                 have qq17 := @Cash.Proof.epsL (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.eps (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                 have qq18 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq16) qq10 _ _ _ 1 1 qq17
                 have qq19 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq18 rfl
                 let qq20 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq10 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                 let qq21 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq20
                 let qq22 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq10 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                 let qq23 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq22
                 have qq24 := Tropic.X.NF.mul qq16 qq10 qq10 qq11 qq21 qq21 qq23 (Tropic.Op.powTwo qq16 qq10) (Tropic.X.NF.atom qq16 qq10) (Tropic.X.NF.atom qq16 qq10) qq19
                 have qq25 := Tropic.Step.square qq16 qq10 qq11 (Tropic.Op.powTwo qq16 qq10)
                 let qq26 := Tropic.Op.sub qq16 qq6 qq14
                 have qq27 := Tropic.X.D.good qq16 true qq26 false qq11 qq23 qq24 qq25
                 have qq28 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq16) qqi4 _ _ _ 1 1 qq17
                 have qq29 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq28 rfl
                 have qq30 := Tropic.X.NF.mul _ qqi4 qqi4 qq13 _ _ _ (Tropic.Op.powTwo qq16 qqi4) (Tropic.X.NF.atom qq16 qqi4) (Tropic.X.NF.atom qq16 qqi4) qq29
                 have qq31 := Tropic.Step.square qq16 qqi4 qq13 (Tropic.Op.powTwo qq16 qqi4)
                 let qq32 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi4 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)))
                 have qq33 := Tropic.X.D.good qq16 true qq26 false qq13 qq32 qq30 qq31
                 let qq34 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi3 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                 have qq35 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 let qq36 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi1 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)))
                 have qq37 := @Cash.Proof.azl (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq36
                 have qq38 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq35 qq37
                 have qq39 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq16 qqi1 qqi3) (Tropic.X.NF.atom qq16 qqi1) (Tropic.X.NF.atom qq16 qqi3) qq38
                 have qq40 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have qq41 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi1 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))) (⟨0, 1, 0⟩)
                   (⟨1, 0, 0⟩) rfl
                 let qq42 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq7 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                 let qq43 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq42
                 have qq44 := @Cash.Proof.azr (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq43
                 have qq45 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq41 qq44
                 have qq46 := @Cash.Proof.azl (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq43
                 have qq47 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq40 qq45 qq46
                 have qq48 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq16 qq7 (qqi1 - qqi3)) (Tropic.X.NF.atom qq16 qq7) qq39 qq47
                 have qq49 := @Cash.Proof.epsL (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq34
                 have qq50 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq16) qqi1 _ _ _ 1 qq49
                 have qq51 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq50 rfl
                 have qq52 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq16) qq4 _ _ _ 1 qq49
                 have qq53 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq52 rfl
                 let qq54 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi1 (nat_lit 1) qq34
                 let qq55 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq54
                 let qq56 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq4 (nat_lit 1) qq34
                 let qq57 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq56
                 have qq58 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq55 qq57
                 have qq59 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq51 qq53 qq58
                 have qq60 := @Cash.Proof.epsL (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq42
                 have qq61 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq16) qqi1 _ _ _ 1 qq60
                 have qq62 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq61 rfl
                 have qq63 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq16) qq4 _ _ _ 1 qq60
                 have qq64 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq63 rfl
                 let qq65 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi1 (nat_lit 1) qq42
                 let qq66 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq65
                 let qq67 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq4 (nat_lit 1) qq42
                 let qq68 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq67
                 have qq69 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq66 qq68
                 have qq70 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq62 qq64 qq69
                 have qq71 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq16) qqi1 _ _ _ 1 1 qq17
                 have qq72 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq71 rfl
                 let qq73 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq4 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                 have qq74 := @Cash.Proof.epsR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq73
                 have qq75 := @Cash.Proof.preR _ (Tropic.X.NF.setup qq16) qqi1 _ _ _ 1 qq74
                 have qq76 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq75 rfl
                 let qq77 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi1 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)))
                 let qq78 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi1 (nat_lit 1) qq73
                 let qq79 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq78
                 have qq80 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq77 qq79
                 have qq81 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq72 qq76 qq80
                 let qq82 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq68 qq66
                 let qq83 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq77 qq79
                 have qq84 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq82 qq83
                 have qq85 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq70 qq81 qq84
                 let qq86 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq57 qq55
                 have qq87 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq86 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq82 qq83)
                 have qq88 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq59 qq85 qq87
                 let qq89 := Tropic.Op.sub qq16 qq7 (qqi1 - qqi3)
                 let qq90 := Tropic.Op.mul qq16 qq5 qq89
                 have qq91 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq73 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have qq92 := @Cash.Proof.azr (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq36
                 have qq93 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq91 qq92
                 have qq94 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq16 qqi1 qq4) (Tropic.X.NF.atom qq16 qqi1) (Tropic.X.NF.atom qq16 qq4) qq93
                 have qq95 := Tropic.X.NF.mul _ qq5 _ qq90 _ _ _ (@Eq.refl (NSA.Obj.El qq2) qq90) qq94 qq48 qq88
                 have qq97 := Tropic.Step.square qq16 qq7 qq8 (Tropic.Op.powTwo qq16 qq7)
                 have qq98 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq16) qq7 _ _ _ 1 1 qq17
                 have qq99 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq98 rfl
                 let qq100 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq7 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                 let qq101 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq100
                 have qq102 := Tropic.X.NF.mul qq16 qq7 qq7 qq8 qq43 qq43 qq101 (Tropic.Op.powTwo qq16 qq7) (Tropic.X.NF.atom qq16 qq7) (Tropic.X.NF.atom qq16 qq7) qq99
                 have qq103 := Tropic.X.D.good qq16 true qq26 false qq8 qq101 qq102 qq97
                 let qq104 := Tropic.Step.zero qq16
                 have qq105 := Tropic.X.NF.sub _ qq104 _ _ (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) _ _ (Tropic.Op.negRow qq16 qqi3) rfl (Tropic.X.NF.atom qq16 qqi3) qq35
                 have qq106 := @Cash.Proof.azr (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq34)
                 have qq107 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq41 qq106
                 have qq108 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq16 (-qqi3) qqi1) qq105 (Tropic.X.NF.atom qq16 qqi1) qq107
                 have qq109 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi1 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))) (⟨1, 0, 0⟩)
                   (⟨0, 1, 0⟩) rfl
                 have qq110 := @Cash.Proof.azr (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq21
                 have qq111 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq109 qq110
                 have qq112 := @Cash.Proof.azl (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq21
                 have qq113 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq40 qq111 qq112
                 have qq114 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq16 qq10 qq9) (Tropic.X.NF.atom qq16 qq10) qq108 qq113
                 have qq115 := @Cash.Proof.epsL (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq20
                 have qq116 := @Cash.Proof.preL (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi1 (@Cash.Proof.eps (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq20 qq20 1 qq115
                 have qq117 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq116 (@Eq.refl Bool true)
                 have qq118 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq16) qq4 _ _ _ 1 qq115
                 have qq119 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq118 (@Eq.refl Bool true)
                 let qq120 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi1 (nat_lit 1) qq20
                 let qq121 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq120
                 let qq122 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq4 (nat_lit 1) qq20
                 let qq123 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq122
                 have qq124 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq121 qq123
                 have qq125 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq117 qq119 qq124
                 have qq126 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq71 rfl
                 have qq127 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq75 rfl
                 let qq128 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi1 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)))
                 let qq129 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq78
                 have qq130 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq128 qq129
                 have qq131 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq126 qq127 qq130
                 let qq132 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq123 qq121
                 let qq133 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq128 qq129
                 have qq134 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq132 qq133
                 have qq135 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq125 qq131 qq134
                 have qq136 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq86 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq132 qq133)
                 have qq137 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq59 qq135 qq136
                 let qq138 := Tropic.Op.sub qq16 qq10 qq9
                 let qq139 := Tropic.Op.mul qq16 qq5 qq138
                 have qq140 := Tropic.X.NF.mul _ _ _ qq139 _ _ _ rfl qq94 qq114 qq137
                 have qq143 := @Cash.Proof.azl (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                 have qq144 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi1 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))) (⟨1, 0, 0⟩)
                   (⟨0, 1, 0⟩) rfl
                 have qq145 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq78 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have qq146 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq128 qq129 qq77 qq79 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                   (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq144 qq145 qq143
                 have qq147 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq122 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have qq148 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq120 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 let qq149 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq122
                 have qq150 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq123 qq121 qq149 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq120) (@Cash.Proof.z (NSA.Obj.El qq2)
                   (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq147 qq148 qq143
                 have qq151 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq150 qq146 qq143
                 have qq152 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq56 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have qq153 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 let qq154 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq54
                 have qq155 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq57 qq55 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq56) qq154 (@Cash.Proof.z (NSA.Obj.El qq2)
                   (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq152 qq153 qq143
                 have qq156 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq151 qq155 qq143
                 have qq157 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq32 qq83
                 let qq158 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq149 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq120)
                 let qq159 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq32 qq83
                 have qq160 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq158 qq159
                 have qq161 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq157 qq160
                 let qq162 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq56) qq154
                 have qq163 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq158 qq159) qq162
                 have qq164 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq161 qq163
                 have qq166 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq101 qq83
                 let qq167 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq101 qq83
                 have qq168 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq32 qq167
                 have qq169 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq166 qq168
                 let qq170 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq32 qq167
                 have qq171 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq158 qq170
                 have qq172 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq169 qq171
                 have qq173 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq158 qq170) qq162
                 have qq174 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq172 qq173
                 let qq175 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq3 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                 have qq176 := @Cash.Proof.epsR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq175
                 have qq177 := @Cash.Proof.preR _ (Tropic.X.NF.setup qq16) qqi1 _ _ _ 1 qq176
                 have qq178 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq177 rfl
                 let qq179 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi1 (nat_lit 1) qq175
                 let qq180 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq179
                 have qq181 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq180 qq129
                 have qq182 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq178 qq127 qq181
                 have qq183 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq16) qq4 _ _ _ 1 1 qq17
                 have qq184 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq183 rfl
                 have qq185 := @Cash.Proof.epsL (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq73
                 have qq186 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq16) qq3 _ _ _ 1 qq185
                 have qq187 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq186 rfl
                 let qq188 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq3 (nat_lit 1) qq73
                 let qq189 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq188
                 let qq190 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq4 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                 let qq191 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq190
                 have qq192 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq189 qq191
                 have qq193 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq187 qq184 qq192
                 let qq194 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq180 qq129
                 let qq195 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq189 qq191
                 have qq196 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq194 qq195
                 have qq197 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq182 qq193 qq196
                 let qq198 := Tropic.Op.sub qq16 qq3 qq4
                 have qq199 := @Eq.refl (NSA.Obj.El qq2) (Tropic.Op.mul qq16 qq198 qq5)
                 have qq200 := @Cash.Proof.azr (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq175)
                 have qq201 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq91 qq200
                 have qq202 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq16 qq3 qq4) (Tropic.X.NF.atom qq16 qq3) (Tropic.X.NF.atom qq16 qq4) qq201
                 have qq203 := Tropic.X.NF.mul _ _ _ _ _ _ _ qq199 qq202 qq94 qq197
                 have qq205 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq188 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have qq206 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq190 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 let qq207 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq188
                 let qq208 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq190
                 have qq209 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq189 qq191 qq207 qq208 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                   (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq205 qq206 qq143
                 have qq210 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq179 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 let qq211 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq179
                 have qq212 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq180 qq129 qq211 qq79 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                   (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq210 qq145 qq143
                 have qq213 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq209 qq212 qq143
                 have qq215 := @Cash.Proof.epsR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq20
                 have qq216 := @Cash.Proof.preR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi1 qq20 (@Cash.Proof.eps (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq20 1 qq215
                 have qq217 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq216 (@Eq.refl Bool true)
                 have qq218 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq23 qq121
                 have qq219 := @Cash.Proof.mulR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq21 qq36 qq21 qq23 qq121 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq121 qq23) qq19 qq217 qq218
                 have qq220 := @Cash.Proof.preR _ (Tropic.X.NF.setup qq16) qqi3 _ _ _ 1 qq215
                 have qq221 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq220 (@Eq.refl Bool true)
                 let qq222 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi3 (nat_lit 1) qq20
                 let qq223 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq222
                 have qq224 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq223 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq121 qq23)
                 have qq225 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq221 qq219 qq224
                 let qq226 := Tropic.Op.mul qq16 qq10 qq138
                 have qq227 := Tropic.X.NF.mul _ qq10 _ qq226 _ _ _ rfl (Tropic.X.NF.atom qq16 qq10) qq114 qq225
                 have qq228 := Tropic.X.D.good _ true qq10 false _ _ (@Tropic.X.NF.sub qq16 qq10 qq104 _ qq21 _ qq21 (@Tropic.Op.subRow qq16 qq10 qq104) (Tropic.X.NF.atom qq16 qq10) rfl qq110) (Tropic.Op.maxY qq16 qq9 qq104)
                 have qq229 := Tropic.X.D.donePos _ _ _ _ qq228 (Tropic.X.NF.atom qq16 qq10)
                 have qq230 := Tropic.Step.prod_sign _ _ qq138 qq226 rfl _ false qq229 (Tropic.Op.maxX qq16 qq9 qq104)
                 let qq231 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq207 qq208
                 let qq232 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq211 qq79
                 let qq233 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq231 qq232
                 have qq234 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq233 qq23
                 let qq235 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq23 qq233
                 have qq236 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq121 qq235
                 have qq237 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq234 qq236
                 let qq238 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq121 qq235
                 have qq239 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq238 qq223
                 have qq240 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq237 qq239
                 have qq242 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq16) qq3 _ _ _ 1 qq49
                 have qq243 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq242 rfl
                 let qq244 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq3 (nat_lit 1) qq34
                 let qq245 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq244
                 have qq246 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq245 qq57
                 have qq247 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq243 qq53 qq246
                 have qq248 := @Cash.Proof.preR _ (Tropic.X.NF.setup qq16) qqi5 _ _ _ 1 qq176
                 have qq249 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq248 rfl
                 have qq250 := @Cash.Proof.preR _ (Tropic.X.NF.setup qq16) qqi5 _ _ _ 1 qq74
                 have qq251 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq250 rfl
                 let qq252 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi5 (nat_lit 1) qq175
                 let qq253 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq252
                 let qq254 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi5 (nat_lit 1) qq73
                 let qq255 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq254
                 have qq256 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq253 qq255
                 have qq257 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq249 qq251 qq256
                 let qq258 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq255 qq253
                 have qq259 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq245 qq57) qq258
                 have qq260 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq247 qq257 qq259
                 let qq261 := Tropic.Op.sub qq16 qqi3 qqi5
                 have qq262 := @Eq.refl (NSA.Obj.El qq2) (Tropic.Op.mul qq16 qq198 qq261)
                 let qq263 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi5 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                 have qq264 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq263 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have qq265 := @Cash.Proof.azr (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq34)
                 have qq266 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq264 qq265
                 have qq267 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq16 qqi3 qqi5) (Tropic.X.NF.atom qq16 qqi3) (Tropic.X.NF.atom qq16 qqi5) qq266
                 have qq268 := Tropic.X.NF.mul _ _ _ _ _ _ _ qq262 qq202 qq267 qq260
                 have qq269 := @Iff.mp _ (Tropic.Good qq16 true true qq261) (Tropic.Op.leSub qq16 qqi3 qqi5) qqi6
                 have qq270 := Tropic.Step.prod_sign _ _ _ _ qq262 false _ (Tropic.Op.minY qq16 qqi5 qq3) qq269
                 have qq271 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq244 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 let qq272 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq244
                 have qq273 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq245 qq57 qq272 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq56) (@Cash.Proof.z (NSA.Obj.El qq2)
                   (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq271 qq152 qq143
                 have qq274 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq254 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have qq275 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq252 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 let qq276 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq254
                 let qq277 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq252
                 have qq278 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq255 qq253 qq276 qq277 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                   (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq274 qq275 qq143
                 have qq279 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq273 qq278 qq143
                 have qq280 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ qq26 true _ _ qq268 qq270) qq279
                 have qq281 := @Cash.Proof.epsL (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq263
                 have qq282 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq16) qqi1 _ _ _ 1 qq281
                 have qq283 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq282 rfl
                 let qq284 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi1 (nat_lit 1) qq263
                 let qq285 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq284
                 have qq286 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq285 qq255
                 have qq287 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq283 qq251 qq286
                 let qq288 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq255 qq285
                 have qq289 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq86 qq288
                 have qq290 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq59 qq287 qq289
                 let qq291 := Tropic.Op.mul qq16 qq5 qq261
                 have qq292 := Tropic.X.NF.mul _ _ _ qq291 _ _ _ rfl qq94 qq267 qq290
                 have qq294 := @Cash.Proof.epsL (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq56
                 have qq295 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) qq294 (@Eq.refl Bool true)
                 have qq296 := @Cash.Proof.epsL (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq54
                 have qq297 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq296 rfl
                 let qq298 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 2, 0⟩) qq56
                 let qq299 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨2, 0, 0⟩) qq54
                 have qq300 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq298 qq299
                 have qq301 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq295 qq297 qq300
                 have qq302 := @Cash.Proof.epsL (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq254
                 have qq303 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq302 (@Eq.refl Bool true)
                 have qq304 := @Cash.Proof.epsL (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq284
                 have qq305 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) qq304 rfl
                 let qq306 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨2, 0, 0⟩) qq254
                 let qq307 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 2, 0⟩) qq284
                 have qq308 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq306 qq307
                 have qq309 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq303 qq305 qq308
                 have qq310 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq298 qq299) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq306 qq307)
                 have qq311 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq301 qq309 qq310
                 have qq313 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq56 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                 have qq314 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq272 qq57
                 let qq315 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq272 qq57
                 have qq316 := @Cash.Proof.left1 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq272 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq56) qq298 qq57 qq315 qq313 qq314
                 have qq317 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq315 qq299
                 have qq318 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq316 qq317
                 have qq319 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq254 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                 have qq320 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq255 qq277
                 let qq321 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq255 qq277
                 have qq322 := @Cash.Proof.left0 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq276 qq277 qq306 qq255 qq321 qq319 qq320
                 have qq323 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq321 qq307
                 have qq324 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq322 qq323
                 let qq325 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq315 qq299
                 let qq326 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq321 qq307
                 have qq327 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq325 qq326
                 have qq328 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq318 qq324 qq327
                 let qq329 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq325 qq326
                 have qq330 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq223 qq329
                 have qq331 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq238 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq329 qq223)
                 have qq332 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq330 qq331
                 have qq334 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq32 qq23
                 have qq335 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq77 qq231
                 have qq336 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq78 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                 let qq337 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨2, 0, 0⟩) qq78
                 have qq338 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq211 qq337
                 have qq339 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq336 qq338
                 let qq340 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq77 qq231
                 let qq341 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq211 qq337
                 have qq342 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq340 qq341
                 have qq343 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq335 qq339 qq342
                 let qq344 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq340 qq341
                 have qq345 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq101 qq344
                 have qq346 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq343 qq345
                 let qq347 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq23 qq32
                 let qq348 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq101 qq344
                 have qq349 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq347 qq348
                 have qq350 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq334 qq346 qq349
                 have qq351 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq120 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have qq352 := @Cash.Proof.azr (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq149
                 have qq353 := @Cash.Proof.left1 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq149 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq120) qq121 (@Cash.Proof.z (NSA.Obj.El qq2)
                   (Tropic.X.NF.setup qq16)) qq149 qq351 qq352
                 let qq354 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq347 qq348
                 have qq355 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq149 qq354
                 have qq356 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq353 qq350 qq355
                 have qq357 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq54 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                 have qq358 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq272 qq55
                 have qq359 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have qq360 := @Cash.Proof.azr (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq272
                 have qq361 := @Cash.Proof.right1 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq272 qq57 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq56) (@Cash.Proof.z (NSA.Obj.El qq2)
                   (Tropic.X.NF.setup qq16)) qq272 qq359 qq360
                 have qq362 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq361 qq357 qq358
                 let qq363 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq272 qq55
                 have qq364 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq363 qq326
                 have qq365 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq362 qq364
                 let qq366 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq363 qq326
                 have qq367 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq366 qq223
                 have qq368 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq365 qq367
                 have qq369 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq149 qq354) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq366 qq223)
                 have qq370 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq356 qq368 qq369
                 have qq372 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq16) qqi3 _ _ _ 1 1 qq17
                 have qq373 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq372 rfl
                 have qq374 := @Cash.Proof.epsR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq34
                 have qq375 := @Cash.Proof.preR _ (Tropic.X.NF.setup qq16) qqi5 _ _ _ 1 qq374
                 have qq376 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq375 rfl
                 let qq377 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi3 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)))
                 let qq378 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi5 (nat_lit 1) qq34
                 let qq379 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq378
                 have qq380 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq377 qq379
                 have qq381 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq373 qq376 qq380
                 have qq382 := @Cash.Proof.preR _ (Tropic.X.NF.setup qq16) qqi5 _ _ _ 1 qq215
                 have qq383 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq382 (@Eq.refl Bool true)
                 let qq384 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi5 (nat_lit 1) qq20
                 let qq385 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq384
                 have qq386 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq223 qq385
                 have qq387 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq221 qq383 qq386
                 have qq388 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq55 qq285
                 let qq389 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq55 qq285
                 have qq390 := @Cash.Proof.mulR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq34) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)
                   (⟨0, 1, 0⟩) qq263) qq36 qq55 qq285 qq389 qq51 qq283 qq388
                 let qq391 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq385 qq223
                 have qq392 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq391 qq389
                 have qq393 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq387 qq390 qq392
                 have qq394 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq379 qq377) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq389 qq391)
                 have qq395 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq381 qq393 qq394
                 have qq396 := Tropic.X.NF.mul _ _ _ _ _ _ _ rfl qq114 qq267 qq395
                 have qq397 := @Eq.refl (NSA.Obj.El qq2) (Tropic.Op.mul qq16 qq138 qq261)
                 have qq398 := Tropic.Step.prod_sign _ _ _ _ qq397 false _ (Tropic.Op.maxX qq16 qq9 qq104) qq269
                 have qq399 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq378 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have qq400 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi3 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))) (⟨1, 0, 0⟩)
                   (⟨0, 1, 0⟩) rfl
                 have qq401 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq399 qq400 qq143
                 have qq402 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq284 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have qq403 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq153 qq402 qq143
                 have qq404 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq384 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have qq405 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq222 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 let qq406 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq384
                 let qq407 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq222
                 have qq408 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq385 qq223 qq406 qq407 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                   (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq404 qq405 qq143
                 have qq409 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq403 qq408 qq143
                 have qq410 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq401 qq409 qq143
                 have qq411 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ qq26 true _ _ qq396 qq398) qq410
                 have qq412 := @Eq.refl (NSA.Obj.El qq2) (Tropic.Op.mul qq16 qq198 qq10)
                 have qq413 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq16) qq3 _ _ _ 1 qq115
                 have qq414 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq413 (@Eq.refl Bool true)
                 let qq415 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq3 (nat_lit 1) qq20
                 let qq416 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq415
                 have qq417 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq416 qq123
                 have qq418 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq414 qq119 qq417
                 have qq419 := Tropic.X.NF.mul _ _ _ _ _ _ _ qq412 qq202 (Tropic.X.NF.atom qq16 qq10) qq418
                 have qq420 := Tropic.Step.prod_sign _ _ _ _ rfl false _ (Tropic.Op.minY qq16 qqi5 qq3) qq229
                 let qq421 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi3 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)))
                 let qq422 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq123 qq416
                 have qq423 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq421 qq422
                 let qq424 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq378
                 let qq425 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq421 qq422
                 have qq426 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq424 qq425
                 have qq427 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq423 qq426
                 let qq428 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq284
                 let qq429 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq406 qq407
                 have qq430 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq424 qq425) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node
                   (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq154 qq428) qq429)
                 have qq431 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq427 qq430
                 have qq432 := Tropic.X.D.plus _ _ _ _ _ _ qq411 (Tropic.X.D.good _ _ qq26 false _ _ qq419 qq420) qq431
                 have qq433 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq16) qqi5 _ _ _ 1 1 qq17
                 have qq434 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq433 rfl
                 have qq435 := @Cash.Proof.epsL (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq175
                 have qq436 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq16) qqi5 _ _ _ 1 qq435
                 have qq437 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq436 rfl
                 let qq438 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi5 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                 let qq439 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq438
                 have qq440 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq439 qq277
                 have qq441 := @Cash.Proof.mulR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq263) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)
                   (⟨1, 0, 0⟩) qq175) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq263) qq439 qq277 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq439 qq277) qq434 qq437 qq440
                 have qq442 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq248 rfl
                 have qq443 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq16) qq3 _ _ _ 1 1 qq17
                 have qq444 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq443 rfl
                 let qq445 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq3 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                 let qq446 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq445
                 have qq447 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq277 qq446
                 have qq448 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq442 qq444 qq447
                 have qq449 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq439 qq446
                 have qq450 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq252 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                 have qq451 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq439 qq446) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨2, 0, 0⟩) qq252)
                 have qq452 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq449 qq450 qq451
                 have qq453 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq441 qq448 qq452
                 let qq454 := Tropic.Op.sub qq16 qq3 (-qqi5)
                 have qq455 := @Eq.refl (NSA.Obj.El qq2) (Tropic.Op.mul qq16 qq454 qq454)
                 have qq456 := Tropic.X.NF.sub _ qq104 _ _ (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) _ _ (Tropic.Op.negRow qq16 qqi5) rfl (Tropic.X.NF.atom qq16 qqi5) qq264
                 have qq457 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq263 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have qq458 := @Cash.Proof.azl (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq175)
                 have qq459 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq457 qq458
                 have qq460 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq16 qq3 (-qqi5)) (Tropic.X.NF.atom qq16 qq3) qq456 qq459
                 have qq461 := Tropic.X.NF.mul _ _ _ _ _ _ _ qq455 qq460 qq460 qq453
                 have qq462 := Tropic.X.D.good _ true qq26 false _ _ qq461 (@Tropic.Step.square qq16 qq454 _ qq455)
                 have qq463 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq16) qqi5 _ _ _ 1 qq49
                 have qq464 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq463 rfl
                 have qq465 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq433 rfl
                 let qq466 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq438
                 have qq467 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq424 qq466
                 have qq468 := @Cash.Proof.mulR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq34) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)
                   (⟨0, 1, 0⟩) qq263) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq263) qq424 qq466 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq424 qq466) qq464 qq465 qq467
                 have qq469 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq245 qq253
                 have qq470 := @Cash.Proof.mulR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq34) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)
                   (⟨0, 1, 0⟩) qq263) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq175) qq245 qq253 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq245 qq253) qq243 qq249 qq469
                 have qq471 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq424 qq466) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq245 qq253)
                 have qq472 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq468 qq470 qq471
                 have qq473 := Tropic.X.NF.mul _ _ _ _ _ _ _ rfl qq460 qq267 qq472
                 let qq475 := Tropic.Op.sub qq16 qq3 qqi2
                 let qq476 := qqi1 - qqi2
                 let qq477 := |qq476|
                 let qq478 := Tropic.Op.neg qq16 qq476
                 let qq479 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                 have qq480 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq479 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have qq481 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq480 qq41 qq143
                 have qq482 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq479 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have qq483 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq482 qq37
                 have qq484 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq16 qqi1 qqi2) (Tropic.X.NF.atom qq16 qqi1) (Tropic.X.NF.atom qq16 qqi2) qq483
                 have qq485 := Tropic.X.NF.sub _ qq104 _ _ (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) _ _ (Tropic.Op.negRow qq16 qq476) (@Eq.refl (NSA.Obj.El qq2) qq104) qq484 qq481
                 let qq486 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq477 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                 have qq487 := @Cash.Proof.azl (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq486)
                 have qq488 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq482 qq487
                 have qq489 := @Cash.Proof.azr (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq486)
                 have qq490 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq488 qq109 qq489
                 have qq491 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq16 qq477 qq478) (Tropic.X.NF.atom qq16 qq477) qq485 qq490
                 have qq492 := @Cash.Proof.epsL (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq479
                 have qq493 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq16) qqi1 _ _ _ 1 qq492
                 have qq494 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq493 rfl
                 have qq495 := @Cash.Proof.preR _ (Tropic.X.NF.setup qq16) qqi2 _ _ _ 1 qq74
                 have qq496 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq495 rfl
                 let qq497 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi1 (nat_lit 1) qq479
                 let qq498 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq497
                 let qq499 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi2 (nat_lit 1) qq73
                 let qq500 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq499
                 have qq501 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq498 qq500
                 have qq502 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq494 qq496 qq501
                 have qq503 := @Cash.Proof.epsL (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq486
                 have qq504 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq16) qqi1 _ _ _ 1 qq503
                 have qq505 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq504 rfl
                 have qq506 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq16) qq4 _ _ _ 1 qq503
                 have qq507 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq506 rfl
                 let qq508 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi1 (nat_lit 1) qq486
                 let qq509 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq508
                 let qq510 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq4 (nat_lit 1) qq486
                 let qq511 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq510
                 have qq512 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq509 qq511
                 have qq513 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq505 qq507 qq512
                 let qq514 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq500 qq498
                 let qq515 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq509 qq511
                 have qq516 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq514 qq515
                 have qq517 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq502 qq513 qq516
                 have qq518 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq515 qq514) qq133
                 have qq519 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq517 qq131 qq518
                 let qq520 := Tropic.Op.sub qq16 qq477 qq478
                 let qq521 := Tropic.Op.mul qq16 qq5 qq520
                 have qq522 := Tropic.X.NF.mul _ _ _ qq521 _ _ _ rfl qq94 qq491 qq519
                 have qq525 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq508 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have qq526 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq510 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 let qq527 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq508
                 let qq528 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq510
                 have qq529 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq509 qq511 qq527 qq528 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                   (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq525 qq526 qq143
                 have qq530 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq499 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have qq531 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq497 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 let qq532 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq499
                 let qq533 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq497
                 have qq534 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq500 qq498 qq532 qq533 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                   (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq530 qq531 qq143
                 have qq535 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq529 qq534 qq143
                 have qq536 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq146 qq535 qq143
                 have qq537 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq23 qq83
                 let qq538 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq23 qq83
                 let qq539 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq532 qq533
                 let qq540 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq527 qq528) qq539
                 have qq541 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq538 qq540
                 have qq542 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq537 qq541
                 have qq544 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq23 qq167
                 let qq545 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq23 qq167
                 have qq546 := @Cash.Proof.right1 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq23 qq83 qq101 qq167 qq545 qq166 qq544
                 have qq547 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq545 qq540
                 have qq548 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq546 qq547
                 have qq549 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq495 rfl
                 have qq550 := @Cash.Proof.preR _ (Tropic.X.NF.setup qq16) qqi2 _ _ _ 1 qq176
                 have qq551 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq550 rfl
                 let qq552 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi2 (nat_lit 1) qq175
                 let qq553 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq552
                 have qq554 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq553 qq532
                 have qq555 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq551 qq549 qq554
                 have qq556 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq16) qq3 _ _ _ 1 qq503
                 have qq557 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq556 rfl
                 let qq558 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq3 (nat_lit 1) qq486
                 let qq559 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq558
                 have qq560 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq559 qq511
                 have qq561 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq557 qq507 qq560
                 let qq562 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq553 qq532
                 let qq563 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq511 qq559
                 have qq564 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq562 qq563
                 have qq565 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq555 qq561 qq564
                 have qq566 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq177 rfl
                 have qq567 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq211 qq79
                 let qq568 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq73
                 let qq569 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi1 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)))
                 have qq570 := @Cash.Proof.mulL (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq175) qq568 qq569 qq211 qq79 qq232 qq566 qq76 qq567
                 have qq571 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq563 qq562) qq232
                 have qq572 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq565 qq570 qq571
                 let qq573 := Tropic.Op.sub qq16 qq477 qq476
                 have qq574 := @Eq.refl (NSA.Obj.El qq2) (Tropic.Op.mul qq16 qq198 qq573)
                 have qq575 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq480 qq487
                 have qq576 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq575 qq41 qq489
                 have qq577 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq16 qq477 qq476) (Tropic.X.NF.atom qq16 qq477) qq484 qq576
                 have qq578 := Tropic.X.NF.mul _ _ _ _ _ _ _ qq574 qq202 qq577 qq572
                 have qq579 := Tropic.Step.prod_sign _ _ _ _ qq574 false false (Tropic.Op.minY qq16 qqi5 qq3) (Tropic.Op.maxX qq16 qq476 qq478)
                 have qq580 := @Cash.Proof.epsL (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq510
                 have qq581 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) qq580 (@Eq.refl Bool true)
                 have qq582 := @Cash.Proof.epsL (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq558
                 have qq583 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) qq582 (@Eq.refl Bool true)
                 let qq584 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 1⟩) qq510
                 let qq585 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 1⟩) qq558
                 have qq586 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq584 qq585
                 have qq587 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq581 qq583 qq586
                 have qq588 := @Cash.Proof.epsL (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq552
                 have qq589 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) qq588 (@Eq.refl Bool true)
                 have qq590 := @Cash.Proof.epsL (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq499
                 have qq591 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) qq590 (@Eq.refl Bool true)
                 let qq592 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 1⟩) qq552
                 let qq593 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 1⟩) qq499
                 have qq594 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq592 qq593
                 have qq595 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq589 qq591 qq594
                 let qq596 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq584 qq585
                 let qq597 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq592 qq593
                 have qq598 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq596 qq597
                 have qq599 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq587 qq595 qq598
                 have qq600 := @Cash.Proof.epsL (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq179
                 have qq601 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) qq600 (@Eq.refl Bool true)
                 have qq602 := @Cash.Proof.epsL (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq78
                 have qq603 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) qq602 (@Eq.refl Bool true)
                 let qq604 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 1⟩) qq179
                 let qq605 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 1⟩) qq78
                 have qq606 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq604 qq605
                 have qq607 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq601 qq603 qq606
                 let qq608 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq596 qq597
                 have qq609 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq604 qq605) qq608
                 have qq610 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq607 qq599 qq609
                 have qq611 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ qq26 false _ _ qq578 qq579) qq610
                 have qq612 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq179 (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨0, 3, 1⟩) rfl
                 have qq613 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq78 (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨3, 0, 1⟩) rfl
                 let qq614 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 3, 1⟩) qq179
                 let qq615 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨3, 0, 1⟩) qq78
                 have qq616 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq614 qq615
                 have qq617 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq612 qq613 qq616
                 let qq618 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq614 qq615
                 have qq619 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq231 qq618
                 have qq620 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq617 qq619
                 have qq621 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq231 qq618) qq608
                 have qq622 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq620 qq621
                 have qq623 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq550 rfl
                 let qq624 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq552
                 have qq625 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq624 qq500
                 have qq626 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq623 qq496 qq625
                 let qq627 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq624 qq500
                 have qq628 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq627 qq563
                 have qq629 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq626 qq561 qq628
                 have qq630 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq563 qq627) qq194
                 have qq631 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq629 qq182 qq630
                 have qq632 := Tropic.X.NF.mul _ _ _ _ _ _ _ rfl qq202 qq491 qq631
                 have qq633 := @Eq.refl (NSA.Obj.El qq2) (Tropic.Op.mul qq16 qq198 qq520)
                 have qq634 := Tropic.Step.prod_sign _ _ _ _ qq633 false false (Tropic.Op.minY qq16 qqi5 qq3) (Tropic.Op.maxY qq16 qq476 qq478)
                 have qq635 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) qq600 rfl
                 have qq636 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) qq602 rfl
                 let qq637 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 1⟩) qq179
                 let qq638 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 1⟩) qq78
                 have qq639 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq637 qq638
                 have qq640 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq635 qq636 qq639
                 have qq641 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) qq588 rfl
                 have qq642 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) qq590 rfl
                 let qq643 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 1⟩) qq552
                 let qq644 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 1⟩) qq499
                 have qq645 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq643 qq644
                 have qq646 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq641 qq642 qq645
                 let qq647 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq643 qq644
                 have qq648 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq596 qq647
                 have qq649 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq587 qq646 qq648
                 let qq650 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq637 qq638
                 have qq651 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq650 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq596 qq647)
                 have qq652 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq640 qq649 qq651
                 have qq653 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ qq26 false _ _ qq632 qq634) qq652
                 have qq654 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq16) qq477 _ _ _ 1 1 qq17
                 have qq655 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq654 rfl
                 have qq656 := @Cash.Proof.epsR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq486
                 have qq657 := @Cash.Proof.preR _ (Tropic.X.NF.setup qq16) qqi4 _ _ _ 1 qq656
                 have qq658 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq657 rfl
                 let qq659 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq477 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                 let qq660 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq659
                 let qq661 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi4 (nat_lit 1) qq486
                 let qq662 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq661
                 have qq663 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq660 qq662
                 have qq664 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq655 qq658 qq663
                 have qq665 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq16) qqi4 _ _ _ 1 qq503
                 have qq666 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq665 rfl
                 have qq667 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq28 rfl
                 have qq668 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq662 qq32
                 let qq669 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi4 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                 have qq670 := @Cash.Proof.mulR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq486) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)
                   (⟨0, 1, 0⟩) qq669) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq669) qq662 qq32 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq32 qq662) qq666 qq667 qq668
                 have qq671 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq660 qq32
                 have qq672 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq661 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                 let qq673 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 2, 0⟩) qq661
                 have qq674 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq660 qq32) qq673
                 have qq675 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq671 qq672 qq674
                 have qq676 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq664 qq670 qq675
                 let qq677 := Tropic.Op.sub qq16 qq477 qqi4
                 have qq678 := @Eq.refl (NSA.Obj.El qq2) (Tropic.Op.mul qq16 qq677 qq677)
                 have qq679 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq669 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have qq680 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq679 qq489
                 have qq681 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq16 qq477 qqi4) (Tropic.X.NF.atom qq16 qq477) (Tropic.X.NF.atom qq16 qqi4) qq680
                 have qq682 := Tropic.X.NF.mul _ _ _ _ _ _ _ qq678 qq681 qq681 qq676
                 have qq683 := Tropic.X.D.good _ true qq26 false _ _ qq682 (@Tropic.Step.square qq16 qq677 _ qq678)
                 have qq684 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq650 qq32
                 let qq685 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq32 qq650
                 have qq686 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq660 qq685
                 have qq687 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq684 qq686
                 have qq688 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq647 qq673
                 let qq689 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq647 qq673
                 have qq690 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq596 qq689
                 have qq691 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq688 qq690
                 have qq692 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq660 qq685) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq596 qq689)
                 have qq693 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq687 qq691 qq692
                 have qq694 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq179 (⟨0, 3, 1⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) rfl
                 have qq695 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq78 (⟨3, 0, 1⟩) (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) rfl
                 have qq696 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq614 qq615 qq637 qq638 qq211 qq79 qq232 qq694 qq695 qq567
                 have qq697 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq231 qq232
                 have qq698 := @Cash.Proof.left1 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq231 qq618 qq650 qq232 qq233 qq696 qq697
                 have qq699 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq32 qq233
                 let qq700 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq32 qq233
                 have qq701 := @Cash.Proof.right1 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq32 qq650 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq231 qq618) qq233 qq700 qq698 qq699
                 have qq702 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq660 qq700
                 have qq703 := @Cash.Proof.right1 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq660 qq685 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq231 qq618) qq700 (@Cash.Proof.node (NSA.Obj.El qq2)
                   (Tropic.X.NF.setup qq16) qq660 qq700) qq701 qq702
                 have qq704 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq510 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
                 have qq705 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq558 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
                 have qq706 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq511 qq559
                 have qq707 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq584 qq585 qq584 qq585 qq511 qq559 qq563 qq704 qq705 qq706
                 have qq708 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq552 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                 have qq709 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq499 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                 have qq710 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq592 qq593 qq643 qq644 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                   (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq708 qq709 qq143
                 have qq711 := @Cash.Proof.azl (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq673
                 have qq712 := @Cash.Proof.right0 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq647 qq673 qq597 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq673 qq710 qq711
                 have qq713 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq563 qq673
                 have qq714 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq596 qq597 qq596 qq689 qq563 qq673 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq563 qq673) qq707 qq712 qq713
                 have qq715 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq660 qq700) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq563 qq673)
                 have qq716 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq703 qq714 qq715
                 have qq718 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq539 qq673
                 have qq719 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq510 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have qq720 := @Cash.Proof.azl (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq559
                 have qq721 := @Cash.Proof.right0 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq511 qq559 qq528 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq559 qq719 qq720
                 have qq722 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq527 qq559
                 let qq723 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq527 qq559
                 have qq724 := @Cash.Proof.left1 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq527 qq528 qq563 qq559 qq723 qq721 qq722
                 let qq725 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq539 qq673
                 have qq726 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq723 qq725
                 have qq727 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq724 qq718 qq726
                 have qq728 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq23 qq32
                 have qq729 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq728 qq346 qq349
                 have qq730 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq660 qq354
                 have qq731 := @Cash.Proof.right1 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq660 qq700 qq545 qq354 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq660 qq354) qq729 qq730
                 have qq732 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq660 qq354) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq723 qq725)
                 have qq733 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq731 qq727 qq732
                 have qq735 := @Cash.Proof.epsL (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq669
                 have qq736 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq16) qqi1 _ _ _ 1 qq735
                 have qq737 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq736 rfl
                 have qq738 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq16) qq4 _ _ _ 1 qq735
                 have qq739 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq738 rfl
                 let qq740 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi1 (nat_lit 1) qq669
                 let qq741 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq740
                 let qq742 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq4 (nat_lit 1) qq669
                 let qq743 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq742
                 have qq744 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq741 qq743
                 have qq745 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq737 qq739 qq744
                 have qq746 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq515 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq741 qq743)
                 have qq747 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq513 qq745 qq746
                 let qq748 := Tropic.Op.mul qq16 qq5 qq677
                 have qq749 := Tropic.X.NF.mul _ _ _ qq748 _ _ _ rfl qq94 qq681 qq747
                 have qq750 := @Iff.mp _ (Tropic.Good qq16 true true qq677) (Tropic.Op.leSub qq16 qq477 qqi4) qqi7
                 have qq753 := @Cash.Proof.epsL (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq740
                 have qq754 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) qq753 rfl
                 have qq755 := @Cash.Proof.epsL (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq742
                 have qq756 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq755 (@Eq.refl Bool true)
                 let qq757 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨2, 0, 0⟩) qq742
                 have qq758 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 2, 0⟩) qq740) qq757
                 have qq759 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq754 qq756 qq758
                 have qq760 := @Cash.Proof.epsL (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq508
                 have qq761 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq760 rfl
                 have qq762 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) qq580 rfl
                 let qq763 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨2, 0, 0⟩) qq508
                 let qq764 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 2, 0⟩) qq510
                 have qq765 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq763 qq764
                 have qq766 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq761 qq762 qq765
                 have qq767 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 2, 0⟩) qq740) qq757)
                   (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq763 qq764)
                 have qq768 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq759 qq766 qq767
                 have qq769 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq16) qqi2 _ _ _ 1 qq503
                 have qq770 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq769 rfl
                 let qq771 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi2 (nat_lit 1) qq486
                 let qq772 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq771
                 have qq773 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq772 qq660
                 have qq774 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq770 qq655 qq773
                 have qq775 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq16) qqi2 _ _ _ 1 qq735
                 have qq776 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq775 rfl
                 let qq777 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi2 (nat_lit 1) qq669
                 let qq778 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq777
                 have qq779 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq778 qq662
                 have qq780 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq776 qq658 qq779
                 have qq781 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq660 qq772) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq778 qq662)
                 have qq782 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq774 qq780 qq781
                 have qq783 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq509 qq741
                 have qq784 := @Cash.Proof.mulR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq486) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)
                   (⟨0, 1, 0⟩) qq669) qq36 qq509 qq741 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq741 qq509) qq505 qq737 qq783
                 have qq785 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq660 qq741
                 let qq786 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq741 qq660
                 have qq787 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq786 qq772
                 have qq788 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq785 qq787
                 have qq789 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq778 qq509
                 let qq790 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq778 qq509
                 have qq791 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq790 qq662
                 have qq792 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq789 qq791
                 have qq793 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq786 qq772) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq790 qq662)
                 have qq794 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq788 qq792 qq793
                 have qq795 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq782 qq784 qq794
                 have qq796 := Tropic.X.NF.mul _ _ _ _ _ _ _ rfl qq491 qq681 qq795
                 have qq797 := @Eq.refl (NSA.Obj.El qq2) (Tropic.Op.mul qq16 qq520 qq677)
                 have qq798 := Tropic.Step.prod_sign _ _ _ _ qq797 false _ (Tropic.Op.maxY qq16 qq476 qq478) qq750
                 have qq799 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq771 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have qq800 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq740 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have qq801 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq659 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have qq802 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq800 qq801 qq143
                 have qq803 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq802 qq799 qq143
                 have qq804 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq661 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have qq805 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq777 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have qq806 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq805 qq525 qq143
                 have qq807 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq806 qq804 qq143
                 have qq808 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq803 qq807 qq143
                 have qq809 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ qq26 true _ _ qq796 qq798) qq808
                 have qq810 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq740 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have qq811 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq741 qq757
                 let qq812 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq740
                 let qq813 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq741 qq757
                 have qq814 := @Cash.Proof.left0 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 2, 0⟩) qq740) qq757 qq812 qq741 qq813 qq810 qq811
                 let qq815 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq659
                 have qq816 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq813 qq815
                 have qq817 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq814 qq816
                 let qq818 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq813 qq815
                 let qq819 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq771
                 have qq820 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq818 qq819
                 have qq821 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq817 qq820
                 have qq822 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq508 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have qq823 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq509 qq764
                 let qq824 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq509 qq764
                 have qq825 := @Cash.Proof.left0 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq763 qq764 qq527 qq509 qq824 qq822 qq823
                 let qq826 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq777
                 have qq827 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq826 qq824
                 have qq828 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq825 qq827
                 let qq829 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq826 qq824
                 let qq830 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq661
                 have qq831 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq829 qq830
                 have qq832 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq828 qq831
                 have qq833 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq818 qq819) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq829 qq830)
                 have qq834 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq821 qq832 qq833
                 have qq836 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq16) qq3 _ _ _ 1 qq735
                 have qq837 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq836 rfl
                 let qq838 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq3 (nat_lit 1) qq669
                 let qq839 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq838
                 have qq840 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq839 qq743
                 have qq841 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq837 qq739 qq840
                 have qq842 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq563 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq743 qq839)
                 have qq843 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq561 qq841 qq842
                 have qq844 := Tropic.X.NF.mul _ _ _ _ _ _ _ rfl qq202 qq681 qq843
                 have qq845 := Tropic.Step.prod_sign _ _ _ _ rfl false _ (Tropic.Op.minY qq16 qqi5 qq3) qq750
                 have qq846 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) qq755 rfl
                 have qq847 := @Cash.Proof.epsL (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq838
                 have qq848 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) qq847 (@Eq.refl Bool true)
                 let qq849 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 2, 0⟩) qq742
                 let qq850 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨2, 0, 0⟩) qq838
                 have qq851 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq849 qq850
                 have qq852 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq846 qq848 qq851
                 have qq853 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) qq580 rfl
                 have qq854 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) qq582 rfl
                 let qq855 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨2, 0, 0⟩) qq510
                 let qq856 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 2, 0⟩) qq558
                 have qq857 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq855 qq856
                 have qq858 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq853 qq854 qq857
                 let qq859 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq849 qq850
                 let qq860 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq855 qq856
                 have qq861 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq859 qq860
                 have qq862 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq852 qq858 qq861
                 have qq863 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ qq26 true _ _ qq844 qq845) qq862
                 have qq864 := @Cash.Proof.epsR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq479
                 have qq865 := @Cash.Proof.preR _ (Tropic.X.NF.setup qq16) qqi1 _ _ _ 1 qq864
                 have qq866 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq865 rfl
                 have qq867 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq16) qqi2 _ _ _ 1 qq185
                 have qq868 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq867 rfl
                 let qq869 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq479
                 have qq870 := @Cash.Proof.mulR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq36 qq568 qq869 qq498 qq500 qq514 qq866 qq868 qq501
                 have qq871 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq180 qq189
                 let qq872 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq189 qq180
                 have qq873 := @Cash.Proof.mulR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq36 qq568 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq175) qq180 qq189 qq872 qq178 qq187 qq871
                 have qq874 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq514 qq872
                 have qq875 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq870 qq873 qq874
                 have qq876 := @Eq.refl (NSA.Obj.El qq2) (Tropic.Op.mul qq16 qq475 qq5)
                 have qq877 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq482 qq458
                 have qq878 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq16 qq3 qqi2) (Tropic.X.NF.atom qq16 qq3) (Tropic.X.NF.atom qq16 qqi2) qq877
                 have qq879 := Tropic.X.NF.mul _ _ _ _ _ _ _ qq876 qq878 qq94 qq875
                 have qq881 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq859 qq872
                 have qq882 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq860 qq514
                 have qq883 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq859 qq872) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq860 qq514)
                 have qq884 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq881 qq882 qq883
                 have qq886 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq742 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                 have qq887 := @Cash.Proof.azl (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq850
                 have qq888 := @Cash.Proof.right0 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq849 qq850 qq757 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq850 qq886 qq887
                 have qq889 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq741 qq850
                 let qq890 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq741 qq850
                 have qq891 := @Cash.Proof.left1 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq741 qq757 qq859 qq850 qq890 qq888 qq889
                 have qq892 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq890 qq815
                 have qq893 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq891 qq892
                 have qq894 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq819 qq872
                 let qq895 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq890 qq815
                 let qq896 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq819 qq872
                 have qq897 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq895 qq896
                 have qq898 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq893 qq894 qq897
                 have qq899 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq510 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                 have qq900 := @Cash.Proof.azl (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq856
                 have qq901 := @Cash.Proof.right0 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq855 qq856 qq764 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq856 qq899 qq900
                 have qq902 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq509 qq856
                 let qq903 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq509 qq856
                 have qq904 := @Cash.Proof.left1 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq509 qq764 qq860 qq856 qq903 qq901 qq902
                 have qq905 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq826 qq903
                 have qq906 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq904 qq905
                 have qq907 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq830 qq514
                 let qq908 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq826 qq903
                 let qq909 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq514 qq830
                 have qq910 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq908 qq909
                 have qq911 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq906 qq907 qq910
                 have qq912 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq895 qq896) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq908 qq909)
                 have qq913 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq898 qq911 qq912
                 have qq914 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq865 rfl
                 have qq915 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq16) qqi2 _ _ _ 1 1 qq17
                 have qq916 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq915 rfl
                 let qq917 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi2 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                 let qq918 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq917
                 have qq919 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq918 qq772
                 let qq920 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq479
                 have qq921 := @Cash.Proof.mulR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq920 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq486) qq869 qq918 qq772 (@Cash.Proof.node (NSA.Obj.El qq2)
                   (Tropic.X.NF.setup qq16) qq918 qq772) qq916 qq770 qq919
                 have qq922 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq918 qq772) qq533
                 have qq923 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq921 qq914 qq922
                 have qq924 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq553 qq559
                 have qq925 := @Cash.Proof.mulR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq920 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq486) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)
                   (⟨1, 0, 0⟩) qq175) qq553 qq559 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq559 qq553) qq551 qq557 qq924
                 have qq926 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq559 qq553) qq211
                 have qq927 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq925 qq566 qq926
                 have qq928 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq772 qq211
                 let qq929 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq772 qq211
                 have qq930 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq918 qq929
                 have qq931 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq928 qq930
                 have qq932 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq533 qq553
                 let qq933 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq553 qq533
                 have qq934 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq559 qq933
                 have qq935 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq932 qq934
                 have qq936 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq918 qq929) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq559 qq933)
                 have qq937 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq931 qq935 qq936
                 have qq938 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq923 qq927 qq937
                 have qq939 := Tropic.X.NF.mul _ _ _ _ _ _ _ rfl qq878 qq577 qq938
                 have qq941 := @Cash.Proof.epsL (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq917
                 have qq942 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) qq941 rfl
                 have qq943 := @Cash.Proof.epsL (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq771
                 have qq944 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) qq943 rfl
                 have qq945 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) qq600 rfl
                 let qq946 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 1⟩) qq771
                 have qq947 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq946 qq637
                 have qq948 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq944 qq945 qq947
                 let qq949 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 1⟩) qq917
                 let qq950 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq946 qq637
                 have qq951 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq949 qq950
                 have qq952 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq942 qq948 qq951
                 have qq953 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) qq582 rfl
                 have qq954 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) qq588 rfl
                 have qq955 := @Cash.Proof.epsL (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq497
                 have qq956 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) qq955 rfl
                 have qq957 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq643 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 1⟩) qq497)
                 have qq958 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq954 qq956 qq957
                 let qq959 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 1⟩) qq558
                 let qq960 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq643 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 1⟩) qq497)
                 have qq961 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq959 qq960
                 have qq962 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq953 qq958 qq961
                 have qq963 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq949 qq950) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq959 qq960)
                 have qq964 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq952 qq962 qq963
                 have qq966 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq915 rfl
                 let qq967 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq917
                 have qq968 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq967 qq772
                 have qq969 := @Cash.Proof.mulR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq869 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq486) qq869 qq967 qq772 (@Cash.Proof.node (NSA.Obj.El qq2)
                   (Tropic.X.NF.setup qq16) qq967 qq772) qq966 qq770 qq968
                 have qq970 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq967 qq772) qq498
                 have qq971 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq969 qq866 qq970
                 have qq972 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq624 qq559
                 have qq973 := @Cash.Proof.mulR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq869 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq486) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)
                   (⟨1, 0, 0⟩) qq175) qq624 qq559 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq559 qq624) qq623 qq557 qq972
                 have qq974 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq559 qq624) qq180
                 have qq975 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq973 qq178 qq974
                 have qq976 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq772 qq180
                 let qq977 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq772 qq180
                 have qq978 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq967 qq977
                 have qq979 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq976 qq978
                 have qq980 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq498 qq624
                 let qq981 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq624 qq498
                 have qq982 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq559 qq981
                 have qq983 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq980 qq982
                 have qq984 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq967 qq977) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq559 qq981)
                 have qq985 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq979 qq983 qq984
                 have qq986 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq971 qq975 qq985
                 have qq987 := Tropic.X.NF.mul _ _ _ _ _ _ _ rfl qq878 qq491 qq986
                 have qq989 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) qq941 rfl
                 have qq990 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) qq600 rfl
                 have qq991 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq946 qq604
                 let qq992 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq946 qq604
                 have qq993 := @Cash.Proof.mulR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq772 qq180 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 1⟩) (@Cash.Proof.eps (NSA.Obj.El qq2)
                   (Tropic.X.NF.setup qq16))) qq946 qq604 qq992 qq944 qq990 qq991
                 let qq994 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 1⟩) qq917
                 have qq995 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq994 qq992
                 have qq996 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq989 qq993 qq995
                 have qq997 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) qq588 rfl
                 have qq998 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) qq955 rfl
                 have qq999 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq592 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 1⟩) qq497)
                 have qq1000 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq997 qq998 qq999
                 let qq1001 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq592 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 1⟩) qq497)
                 have qq1002 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq959 qq1001
                 have qq1003 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq953 qq1000 qq1002
                 have qq1004 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq994 qq992) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq959 qq1001)
                 have qq1005 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq996 qq1003 qq1004
                 have qq1007 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq917 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                 have qq1008 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq771 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
                 have qq1009 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq179 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                 have qq1010 := @Cash.Proof.azr (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq819
                 have qq1011 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq946 qq637 qq946 qq604 qq819 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq819 qq1008 qq1009 qq1010
                 have qq1012 := @Cash.Proof.azl (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq819
                 have qq1013 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq949 qq950 qq994 qq992 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq819 qq819 qq1007 qq1011 qq1012
                 have qq1014 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq558 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
                 have qq1015 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq552 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                 have qq1016 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq497 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                 have qq1017 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq643 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 1⟩) qq497) qq592 (@Cash.Proof.leaf (NSA.Obj.El qq2)
                   (Tropic.X.NF.setup qq16) (⟨1, 0, 1⟩) qq497) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2)
                   (Tropic.X.NF.setup qq16)) qq1015 qq1016 qq143
                 let qq1018 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq558
                 have qq1019 := @Cash.Proof.azr (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1018
                 have qq1020 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1014 qq1017 qq1019
                 have qq1021 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq819 qq1018
                 have qq1022 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1013 qq1020 qq1021
                 have qq1023 := @Eq.refl (NSA.Obj.El qq2) (Tropic.Op.mul qq16 qq475 qq677)
                 have qq1024 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq772 qq778
                 have qq1025 := @Cash.Proof.mulR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq486) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)
                   (⟨0, 1, 0⟩) qq669) qq869 qq772 qq778 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq772 qq778) qq770 qq776 qq1024
                 have qq1026 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq559 qq839
                 have qq1027 := @Cash.Proof.mulR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq486) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)
                   (⟨0, 1, 0⟩) qq669) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq175) qq559 qq839 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq839 qq559) qq557 qq837 qq1026
                 have qq1028 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq772 qq839
                 have qq1029 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq778 qq559
                 let qq1030 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq778 qq559
                 have qq1031 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq839 qq772) qq1030
                 have qq1032 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1028 qq1029 qq1031
                 have qq1033 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq1025 qq1027 qq1032
                 have qq1034 := Tropic.X.NF.mul _ _ _ _ _ _ _ qq1023 qq878 qq681 qq1033
                 have qq1036 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) qq847 rfl
                 have qq1037 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) qq943 rfl
                 let qq1038 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 2, 0⟩) qq838
                 let qq1039 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 2, 0⟩) qq771
                 have qq1040 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1038 qq1039
                 have qq1041 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq1036 qq1037 qq1040
                 have qq1042 := @Cash.Proof.epsL (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq777
                 have qq1043 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq1042 rfl
                 have qq1044 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq582 rfl
                 let qq1045 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨2, 0, 0⟩) qq558
                 have qq1046 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨2, 0, 0⟩) qq777) qq1045
                 have qq1047 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq1043 qq1044 qq1046
                 have qq1048 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1038 qq1039) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)
                   (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨2, 0, 0⟩) qq777) qq1045)
                 have qq1049 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq1041 qq1047 qq1048
                 have qq1051 := @Cash.Proof.epsR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq669
                 have qq1052 := @Cash.Proof.preR _ (Tropic.X.NF.setup qq16) qqi2 _ _ _ 1 qq1051
                 have qq1053 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq1052 rfl
                 have qq1054 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq665 rfl
                 have qq1055 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq826 qq830
                 let qq1056 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq669
                 have qq1057 := @Cash.Proof.mulR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq869 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq486) qq1056 qq826 qq830 (@Cash.Proof.node (NSA.Obj.El qq2)
                   (Tropic.X.NF.setup qq16) qq826 qq830) qq1053 qq1054 qq1055
                 have qq1058 := @Cash.Proof.preR _ (Tropic.X.NF.setup qq16) qqi1 _ _ _ 1 qq1051
                 have qq1059 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq1058 rfl
                 have qq1060 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq826 qq830) qq812
                 have qq1061 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq1057 qq1059 qq1060
                 let qq1062 := Tropic.Op.mul qq16 qqi4 qq520
                 have qq1063 := Tropic.X.NF.mul _ qqi4 _ qq1062 _ _ _ rfl (Tropic.X.NF.atom qq16 qqi4) qq491 qq1061
                 have qq1067 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq175 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have qq1068 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq482 qq1067 qq143
                 have qq1069 := Tropic.X.D.good _ true qq5 false _ _ qq202 (Tropic.Op.minY qq16 qqi5 qq3)
                 have qq1070 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq920 qq568
                 have qq1071 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq175 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have qq1072 := @Cash.Proof.azl (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq568
                 have qq1073 := @Cash.Proof.right0 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq175) qq568 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)
                   (⟨0, 1, 0⟩) qq175) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq568 qq1071 qq1072
                 have qq1074 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1073 qq1070
                 have qq1077 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq669 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have qq1078 := Tropic.X.D.good _ true qq5 false _ _ qq491 (Tropic.Op.maxY qq16 qq476 qq478)
                 have qq1079 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq486 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have qq1080 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1079 qq679 qq143
                 have qq1081 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ qq5 _ _ _ qq681 qq750) qq1080
                 have qq1082 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq36 qq1056
                 have qq1083 := @Cash.Proof.azr (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq869
                 have qq1084 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1079 qq1083
                 have qq1085 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq869 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1056 qq36)
                 have qq1086 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1084 qq1082 qq1085
                 have qq1087 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq679 qq37
                 have qq1088 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq869 qq36
                 have qq1089 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1087 qq1088
                 have qq1091 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq568 qq36
                 let qq1092 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq36 qq568
                 have qq1093 := @Cash.Proof.azl (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1092
                 have qq1094 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq480 qq1091 qq1093
                 have qq1100 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1038 qq812
                 let qq1101 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq812 qq1038
                 have qq1102 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1101 qq1039
                 have qq1103 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1100 qq1102
                 have qq1104 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq777 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have qq1105 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq778 qq1045
                 let qq1106 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq778 qq1045
                 have qq1107 := @Cash.Proof.left0 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨2, 0, 0⟩) qq777) qq1045 qq826 qq778 qq1106 qq1104 qq1105
                 have qq1108 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1106 qq830
                 have qq1109 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1107 qq1108
                 have qq1110 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1101 qq1039) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1106 qq830)
                 have qq1111 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1103 qq1109 qq1110
                 have qq1113 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq771 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                 have qq1114 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1101 qq772
                 have qq1115 := @Cash.Proof.right1 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1101 qq1039 qq819 qq772 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1101 qq772) qq1113 qq1114
                 have qq1116 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq558 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                 have qq1117 := @Cash.Proof.right1 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq778 qq1045 qq1018 qq559 qq1030 qq1116 qq1029
                 have qq1118 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1030 qq830
                 let qq1119 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1030 qq830
                 have qq1120 := @Cash.Proof.right0 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1106 qq830 qq1018 qq1030 qq1119 qq1117 qq1118
                 have qq1121 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1101 qq772) qq1119
                 have qq1122 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1115 qq1120 qq1121
                 have qq1124 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq838 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                 have qq1125 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq741 qq850 qq812 qq1038 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                   (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq800 qq1124 qq143
                 have qq1126 := @Cash.Proof.azl (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq815
                 have qq1127 := @Cash.Proof.left0 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq890 qq815 qq1101 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq815 qq1125 qq1126
                 have qq1128 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq771 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have qq1129 := @Cash.Proof.azl (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq872
                 have qq1130 := @Cash.Proof.left0 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq819 qq872 qq772 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq872 qq1128 qq1129
                 have qq1131 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq815 qq872
                 have qq1132 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq895 qq896 qq1101 qq772 qq815 qq872 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq815 qq872) qq1127 qq1130 qq1131
                 have qq1133 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq777 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have qq1134 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq558 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have qq1135 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq509 qq1018
                 let qq1136 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq509 qq1018
                 have qq1137 := @Cash.Proof.left1 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq509 qq856 qq559 qq1018 qq1136 qq1134 qq1135
                 have qq1138 := @Cash.Proof.azl (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1136
                 have qq1139 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1133 qq1137 qq1138
                 have qq1140 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq661 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                 let qq1141 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨2, 0, 0⟩) qq661
                 have qq1142 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq514 qq1141
                 have qq1143 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1140 qq1142
                 let qq1144 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq514 qq1141
                 have qq1145 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1136 qq1144
                 have qq1146 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1139 qq1143 qq1145
                 have qq1147 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq815 qq872) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1136 qq1144)
                 have qq1148 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1132 qq1146 qq1147
                 have qq1150 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq179 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have qq1151 := @Cash.Proof.azl (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq337
                 have qq1152 := @Cash.Proof.left0 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq211 qq337 qq180 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq337 qq1150 qq1151
                 have qq1153 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq188 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have qq1154 := @Cash.Proof.azl (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq208
                 have qq1155 := @Cash.Proof.left0 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq207 qq208 qq189 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq208 qq1153 qq1154
                 have qq1156 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq77 qq208
                 let qq1157 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq77 qq208
                 have qq1158 := @Cash.Proof.left1 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq77 qq231 qq189 qq208 qq1157 qq1155 qq1156
                 have qq1159 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1157 qq337
                 have qq1160 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1158 qq1152 qq1159
                 let qq1161 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1157 qq337
                 have qq1162 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq101 qq1161
                 have qq1163 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1160 qq1162
                 let qq1164 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq101 qq1161
                 have qq1165 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq347 qq1164
                 have qq1166 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1163 qq1165
                 let qq1167 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq347 qq1164
                 have qq1168 := @Cash.Proof.azl (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1167
                 have qq1169 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq801 qq1166 qq1168
                 have qq1170 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq508 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have qq1171 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq558 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have qq1172 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq527 qq559 qq509 qq1018 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                   (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq1170 qq1171 qq143
                 have qq1173 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq499 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have qq1174 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq497 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have qq1175 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq532 qq533 qq500 qq498 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                   (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq1173 qq1174 qq143
                 have qq1176 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq661 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                 have qq1177 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq539 qq673 qq514 qq1141 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                   (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq1175 qq1176 qq143
                 have qq1178 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq723 qq725 qq1136 qq1144 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                   (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq1172 qq1177 qq143
                 have qq1179 := @Cash.Proof.azr (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1167
                 have qq1180 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq660 qq354) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq723 qq725)
                   (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq815 qq872) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1136 qq1144) qq1167 (@Cash.Proof.z (NSA.Obj.El qq2)
                   (Tropic.X.NF.setup qq16)) qq1167 qq1169 qq1178 qq1179
                 have qq1181 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq16) qqi1 _ _ _ 1 qq185
                 have qq1182 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq1181 rfl
                 have qq1183 := @Cash.Proof.mulR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq36 qq568 qq36 qq128 qq129 qq133 qq126 qq1182 qq130
                 have qq1184 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq129 qq191
                 have qq1185 := @Cash.Proof.mulR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq36 qq568 qq568 qq129 qq191 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq191 qq129) qq127 qq184 qq1184
                 have qq1186 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq128 qq191
                 have qq1187 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq78 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                 let qq1188 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq128 qq191
                 let qq1189 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 2, 0⟩) qq78
                 have qq1190 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1188 qq1189
                 have qq1191 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1186 qq1187 qq1190
                 have qq1192 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq1183 qq1185 qq1191
                 let qq1193 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1188 qq1189
                 have qq1194 := Tropic.X.NF.mul qq16 qq5 qq5 qq6 qq1092 qq1092 qq1193 (Tropic.Op.powTwo qq16 qq5) qq94 qq94 qq1192
                 have qq1195 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq101 qq23
                 let qq1196 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq23 qq101
                 have qq1197 := Tropic.X.NF.add qq16 qq8 qq11 qq12 qq101 qq23 qq1196 rfl qq102 qq24 qq1195
                 have qq1198 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq347 qq101
                 have qq1199 := @Cash.Proof.left0 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq23 qq101 qq32 qq347 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq347 qq101) qq728 qq1198
                 have qq1200 := Tropic.X.NF.add qq16 qq12 qq13 qq14 qq1196 qq32 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq347 qq101) (@Eq.refl (NSA.Obj.El qq2) qq14) qq1197 qq30 qq1199
                 have qq1201 := @Cash.Proof.azl (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1193
                 have qq1202 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have qq1203 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi4 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))) (⟨0, 1, 0⟩)
                   (⟨1, 0, 0⟩) rfl
                 have qq1204 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq22) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩)
                   (@Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi4 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)))) qq23 qq32 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z
                   (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq1202 qq1203 qq143
                 have qq1205 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq100 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have qq1206 := @Cash.Proof.left0 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq100) qq1193 qq101 (@Cash.Proof.z (NSA.Obj.El qq2)
                   (Tropic.X.NF.setup qq16)) qq1193 qq1205 qq1201
                 have qq1207 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1204 qq1206 qq1201
                 have qq1208 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq16 qq6 qq14) qq1194 qq1200 qq1207
                 have qq1209 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq100 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have qq1210 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi1 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))) (⟨0, 1, 0⟩)
                   (⟨1, 0, 0⟩) rfl
                 have qq1211 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq190 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have qq1212 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1210 qq1211 qq143
                 have qq1213 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq78 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                 have qq1214 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1157 qq337 qq1188 qq1189 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                   (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq1212 qq1213 qq143
                 have qq1215 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq101 qq1161 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq100) qq1193 (@Cash.Proof.z (NSA.Obj.El qq2)
                   (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq1209 qq1214 qq143
                 have qq1216 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have qq1217 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi4 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))) (⟨1, 0, 0⟩)
                   (⟨0, 1, 0⟩) rfl
                 have qq1218 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq23 qq32 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq22) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)
                   (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi4 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)))) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                   (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq1216 qq1217 qq143
                 have qq1219 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1218 qq1215 qq143
                 have qq1223 := @Eq.refl (NSA.Obj.El qq2) (Tropic.Op.mul qq16 qq454 qq261)
                 have qq1226 := @Cash.Proof.epsL (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq378
                 have qq1227 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq1226 rfl
                 have qq1228 := @Cash.Proof.epsL (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq438
                 have qq1229 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) qq1228 rfl
                 let qq1230 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨2, 0, 0⟩) qq378
                 have qq1231 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1230 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 2, 0⟩) qq438)
                 have qq1232 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq1227 qq1229 qq1231
                 have qq1233 := @Cash.Proof.epsL (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq244
                 have qq1234 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq1233 (@Eq.refl Bool true)
                 have qq1235 := @Cash.Proof.epsL (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq252
                 have qq1236 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) qq1235 (@Eq.refl Bool true)
                 let qq1237 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨2, 0, 0⟩) qq244
                 let qq1238 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 2, 0⟩) qq252
                 have qq1239 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1237 qq1238
                 have qq1240 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq1234 qq1236 qq1239
                 have qq1241 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1230 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 2, 0⟩) qq438))
                   (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1237 qq1238)
                 have qq1242 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq1232 qq1240 qq1241
                 have qq1243 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq438 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                 have qq1244 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1230 qq466
                 let qq1245 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1230 qq466
                 have qq1246 := @Cash.Proof.right1 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1230 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 2, 0⟩) qq438) qq439 qq466 qq1245 qq1243 qq1244
                 have qq1247 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1245 qq446
                 have qq1248 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1246 qq1247
                 have qq1249 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq252 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                 have qq1250 := @Cash.Proof.azr (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1237
                 have qq1251 := @Cash.Proof.right1 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1237 qq1238 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨2, 0, 0⟩) qq252) (@Cash.Proof.z (NSA.Obj.El qq2)
                   (Tropic.X.NF.setup qq16)) qq1237 qq1249 qq1250
                 have qq1252 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1245 qq446) qq1237
                 have qq1253 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1248 qq1251 qq1252
                 have qq1255 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq378 (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                 have qq1256 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq422 qq466
                 let qq1257 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq466 qq422
                 have qq1258 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq421 qq1257
                 have qq1259 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1256 qq1258
                 let qq1260 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq421 qq1257
                 have qq1261 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨3, 0, 0⟩) qq378) qq1260
                 have qq1262 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1255 qq1259 qq1261
                 let qq1263 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨3, 0, 0⟩) qq378) qq1260
                 have qq1264 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1263 qq446
                 have qq1265 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1262 qq1264
                 have qq1266 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq154 qq1237
                 let qq1267 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1237 qq154
                 have qq1268 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1267 qq428
                 have qq1269 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1266 qq1268
                 let qq1270 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1267 qq428
                 have qq1271 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1270 qq429
                 have qq1272 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1269 qq1271
                 have qq1273 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1263 qq446) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1270 qq429)
                 have qq1274 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1265 qq1272 qq1273
                 have qq1275 := @Eq.refl (NSA.Obj.El qq2) (Tropic.Op.mul qq16 qq261 qq261)
                 have qq1276 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq463 rfl
                 have qq1277 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq433 rfl
                 have qq1278 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq379 qq439
                 have qq1279 := @Cash.Proof.mulR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq34) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)
                   (⟨0, 1, 0⟩) qq263) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq263) qq379 qq439 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq379 qq439) qq1276 qq1277 qq1278
                 have qq1280 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq378 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                 have qq1281 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq377 qq439
                 let qq1282 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq377 qq439
                 have qq1283 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 2, 0⟩) qq378) qq1282
                 have qq1284 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1280 qq1281 qq1283
                 have qq1285 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq381 qq1279 qq1284
                 have qq1286 := Tropic.X.NF.mul _ _ _ _ _ _ _ qq1275 qq267 qq267 qq1285
                 have qq1287 := Tropic.X.D.good _ true qq26 false _ _ qq1286 (@Tropic.Step.square qq16 qq261 _ qq1275)
                 have qq1288 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq16) qqi5 _ _ _ 1 qq185
                 have qq1289 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq1288 rfl
                 have qq1290 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq277 qq276
                 let qq1291 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq276 qq277
                 have qq1292 := @Cash.Proof.mulR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq175) qq568 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)
                   (⟨1, 0, 0⟩) qq263) qq277 qq276 qq1291 qq437 qq1289 qq1290
                 have qq1293 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq446 qq189
                 let qq1294 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq189 qq446
                 have qq1295 := @Cash.Proof.mulR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq175) qq568 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)
                   (⟨1, 0, 0⟩) qq175) qq446 qq189 qq1294 qq444 qq187 qq1293
                 have qq1296 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1291 qq1294
                 have qq1297 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq1292 qq1295 qq1296
                 have qq1298 := Tropic.X.NF.mul _ _ _ _ _ _ _ rfl qq460 qq202 qq1297
                 have qq1299 := @Eq.refl (NSA.Obj.El qq2) (Tropic.Op.mul qq16 qq454 qq198)
                 have qq1302 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq254 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have qq1303 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq252 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have qq1304 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq276 qq277 qq255 qq253 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                   (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq1302 qq1303 qq143
                 have qq1305 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq445 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have qq1306 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq205 qq1305 qq143
                 have qq1307 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1306 qq1304 qq143
                 let qq1308 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 2, 0⟩) qq378) qq1282
                 let qq1309 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq445
                 let qq1310 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq207 qq1309
                 have qq1311 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1308 qq1310
                 have qq1312 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1308 qq1310) qq258
                 have qq1313 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1311 qq1312
                 have qq1315 := @Cash.Proof.epsR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq263
                 have qq1316 := @Cash.Proof.preR _ (Tropic.X.NF.setup qq16) qqi1 _ _ _ 1 qq1315
                 have qq1317 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq1316 rfl
                 have qq1318 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq428 qq276
                 let qq1319 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq276 qq428
                 have qq1320 := @Cash.Proof.mulR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq36 qq568 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq263) qq428 qq276 qq1319 qq1317 qq1289 qq1318
                 have qq1321 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1319 qq872
                 have qq1322 := @Cash.Proof.mulL (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq263) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)
                   (⟨1, 0, 0⟩) qq175) qq1092 qq1319 qq872 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq872 qq1319) qq1320 qq873 qq1321
                 have qq1323 := Tropic.X.NF.mul _ _ _ _ _ _ _ rfl qq460 qq94 qq1322
                 have qq1325 := @Cash.Proof.epsL (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq188
                 have qq1326 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) qq1325 (@Eq.refl Bool true)
                 have qq1327 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq600 rfl
                 let qq1328 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 2, 0⟩) qq188
                 let qq1329 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨2, 0, 0⟩) qq179
                 have qq1330 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1328 qq1329
                 have qq1331 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq1326 qq1327 qq1330
                 have qq1332 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) qq302 rfl
                 have qq1333 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq304 rfl
                 let qq1334 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 2, 0⟩) qq254
                 let qq1335 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨2, 0, 0⟩) qq284
                 have qq1336 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1334 qq1335
                 have qq1337 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq1332 qq1333 qq1336
                 have qq1338 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1328 qq1329) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1334 qq1335)
                 have qq1339 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq1331 qq1337 qq1338
                 have qq1341 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq16) qqi5 _ _ _ 1 qq115
                 have qq1342 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq1341 (@Eq.refl Bool true)
                 have qq1343 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq406 qq428
                 have qq1344 := @Cash.Proof.mulR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq21 qq36 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq263) qq406 qq428 (@Cash.Proof.node (NSA.Obj.El qq2)
                   (Tropic.X.NF.setup qq16) qq428 qq406) qq1342 qq1317 qq1343
                 have qq1345 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq424 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq428 qq406)
                 have qq1346 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq464 qq1344 qq1345
                 have qq1347 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq416 qq180
                 have qq1348 := @Cash.Proof.mulR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq21 qq36 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq175) qq416 qq180 (@Cash.Proof.node (NSA.Obj.El qq2)
                   (Tropic.X.NF.setup qq16) qq416 qq180) qq414 qq178 qq1347
                 have qq1349 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq245 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq416 qq180)
                 have qq1350 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq243 qq1348 qq1349
                 have qq1351 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq424 qq416
                 let qq1352 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq424 qq416
                 have qq1353 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1352 qq180
                 have qq1354 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1351 qq1353
                 have qq1355 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq428 qq245
                 let qq1356 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq245 qq428
                 have qq1357 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1356 qq406
                 have qq1358 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1355 qq1357
                 have qq1359 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1352 qq180) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1356 qq406)
                 have qq1360 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1354 qq1358 qq1359
                 have qq1361 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq1346 qq1350 qq1360
                 have qq1362 := Tropic.X.NF.mul _ _ _ _ _ _ _ rfl qq460 qq114 qq1361
                 have qq1364 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq378 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have qq1365 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq415 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 let qq1366 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq415
                 have qq1367 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq424 qq416 qq379 qq1366 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                   (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq1364 qq1365 qq143
                 have qq1368 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1367 qq210 qq143
                 have qq1369 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq284 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have qq1370 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq271 qq1369 qq143
                 have qq1371 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq384 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have qq1372 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1356 qq406 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq272 qq285) qq385 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                   (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq1370 qq1371 qq143
                 have qq1373 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1368 qq1372 qq143
                 have qq1375 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq284 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have qq1376 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1334 qq428
                 let qq1377 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1334 qq428
                 have qq1378 := @Cash.Proof.left1 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1334 qq1335 qq285 qq428 qq1377 qq1375 qq1376
                 have qq1379 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq272 qq1377
                 have qq1380 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1378 qq1379
                 let qq1381 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq272 qq1377
                 have qq1382 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1381 qq385
                 have qq1383 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1380 qq1382
                 have qq1384 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq179 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have qq1385 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1328 qq180
                 let qq1386 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1328 qq180
                 have qq1387 := @Cash.Proof.left1 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1328 qq1329 qq211 qq180 qq1386 qq1384 qq1385
                 let qq1388 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq379 qq1366
                 have qq1389 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1388 qq1386
                 have qq1390 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1387 qq1389
                 have qq1391 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1388 qq1386) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1381 qq385)
                 have qq1392 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1390 qq1383 qq1391
                 have qq1393 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq378 (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨0, 3, 0⟩) rfl
                 have qq1394 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq439 qq1366
                 let qq1395 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq439 qq1366
                 have qq1396 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq377 qq1395
                 have qq1397 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1394 qq1396
                 let qq1398 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq377 qq1395
                 have qq1399 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 3, 0⟩) qq378) qq1398
                 have qq1400 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1393 qq1397 qq1399
                 have qq1401 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq188 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                 have qq1402 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq189 qq1309
                 let qq1403 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq189 qq1309
                 have qq1404 := @Cash.Proof.left0 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq207 qq1309 qq1328 qq189 qq1403 qq1401 qq1402
                 have qq1405 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1403 qq180
                 have qq1406 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1404 qq1405
                 let qq1407 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 3, 0⟩) qq378) qq1398
                 let qq1408 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1403 qq180
                 have qq1409 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1407 qq1408
                 have qq1410 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1400 qq1406 qq1409
                 have qq1411 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq254 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                 have qq1412 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq276 qq253
                 let qq1413 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq276 qq253
                 have qq1414 := @Cash.Proof.left0 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq255 qq253 qq1334 qq276 qq1413 qq1411 qq1412
                 have qq1415 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1413 qq428
                 have qq1416 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1414 qq1415
                 let qq1417 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1413 qq428
                 have qq1418 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq272 qq1417
                 have qq1419 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1416 qq1418
                 let qq1420 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq272 qq1417
                 have qq1421 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1420 qq385
                 have qq1422 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1419 qq1421
                 have qq1423 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1407 qq1408) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1420 qq385)
                 have qq1424 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1410 qq1422 qq1423
                 have qq1426 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq378 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                 have qq1427 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi3 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))) (⟨0, 1, 0⟩)
                   (⟨1, 0, 0⟩) rfl
                 have qq1428 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq438 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have qq1429 := @Cash.Proof.azr (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq123
                 have qq1430 := @Cash.Proof.left1 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq123 qq416 qq1366 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq123 qq1365 qq1429
                 have qq1431 := @Cash.Proof.azl (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq123
                 have qq1432 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq466 qq422 qq439 qq1366 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq123 qq123 qq1428 qq1430 qq1431
                 have qq1433 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq421 qq1257 qq377 qq1395 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq123 qq123 qq1427 qq1432 qq1431
                 have qq1434 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1426 qq1433 qq1431
                 have qq1435 := @Cash.Proof.azr (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq189
                 have qq1436 := @Cash.Proof.right1 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq189 qq1309 qq446 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq189 qq1305 qq1435
                 have qq1437 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq189 qq180
                 have qq1438 := @Cash.Proof.right0 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1403 qq180 qq446 qq189 qq872 qq1436 qq1437
                 have qq1439 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq123 qq872
                 have qq1440 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1263 qq446 qq1407 qq1408 qq123 qq872 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq123 qq872) qq1434 qq1438 qq1439
                 have qq1441 := @Cash.Proof.azl (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq407
                 have qq1442 := @Cash.Proof.left0 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq406 qq407 qq385 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq407 qq1371 qq1441
                 have qq1443 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq244 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have qq1444 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq245 qq154
                 let qq1445 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq245 qq154
                 have qq1446 := @Cash.Proof.left0 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1237 qq154 qq272 qq245 qq1445 qq1443 qq1444
                 have qq1447 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq284 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                 have qq1448 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1413 qq1335
                 let qq1449 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1413 qq1335
                 have qq1450 := @Cash.Proof.right1 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1413 qq428 qq428 qq1335 qq1449 qq1447 qq1448
                 have qq1451 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1445 qq1449
                 have qq1452 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1446 qq1450 qq1451
                 let qq1453 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1445 qq1449
                 have qq1454 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1453 qq407
                 have qq1455 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1452 qq1442 qq1454
                 have qq1456 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq123 qq872) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1453 qq407)
                 have qq1457 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1440 qq1455 qq1456
                 have qq1459 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq122 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have qq1460 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq149 qq354 qq123 qq872 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq1167 qq1167 qq1459 qq1166 qq1168
                 have qq1461 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq244 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have qq1462 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq272 qq55 qq245 qq154 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                   (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq1461 qq153 qq143
                 have qq1463 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq274 qq1303 qq143
                 have qq1464 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq284 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                 have qq1465 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq321 qq307 qq1413 qq1335 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                   (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq1463 qq1464 qq143
                 have qq1466 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq363 qq326 qq1445 qq1449 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                   (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq1462 qq1465 qq143
                 have qq1467 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq366 qq223 qq1453 qq407 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                   (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq1466 qq405 qq143
                 have qq1468 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq149 qq354) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq366 qq223)
                   (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq123 qq872) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1453 qq407) qq1167 (@Cash.Proof.z (NSA.Obj.El qq2)
                   (Tropic.X.NF.setup qq16)) qq1167 qq1460 qq1467 qq1179
                 have qq1473 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq32 qq66
                 let qq1474 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq32 qq66
                 have qq1475 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq68 qq1474
                 have qq1476 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1473 qq1475
                 let qq1477 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq68 qq1474
                 have qq1478 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1477 qq83
                 have qq1479 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1476 qq1478
                 have qq1480 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1477 qq83) qq86
                 have qq1481 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1479 qq1480
                 have qq1483 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq23 qq1477
                 let qq1484 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq23 qq1477
                 have qq1485 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1484 qq83
                 have qq1486 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1483 qq1485
                 have qq1487 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1484 qq83) qq86
                 have qq1488 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1486 qq1487
                 let qq1489 := Tropic.Op.sub qq16 qqi5 qq4
                 have qq1490 := @Eq.refl (NSA.Obj.El qq2) (Tropic.Op.mul qq16 qq1489 qq1489)
                 have qq1491 := @Cash.Proof.azr (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq263)
                 have qq1492 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq91 qq1491
                 have qq1493 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq16 qqi5 qq4) (Tropic.X.NF.atom qq16 qqi5) (Tropic.X.NF.atom qq16 qq4) qq1492
                 have qq1494 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq439 qq276
                 have qq1495 := @Cash.Proof.mulR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq263) qq568 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)
                   (⟨1, 0, 0⟩) qq263) qq439 qq276 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq439 qq276) qq434 qq1289 qq1494
                 have qq1496 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq250 rfl
                 have qq1497 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq276 qq191
                 have qq1498 := @Cash.Proof.mulR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq263) qq568 qq568 qq276 qq191 (@Cash.Proof.node (NSA.Obj.El qq2)
                   (Tropic.X.NF.setup qq16) qq191 qq276) qq1496 qq184 qq1497
                 have qq1499 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq439 qq191
                 have qq1500 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq254 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                 have qq1501 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq439 qq191) qq1334
                 have qq1502 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1499 qq1500 qq1501
                 have qq1503 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq1495 qq1498 qq1502
                 have qq1504 := Tropic.X.NF.mul _ _ _ _ _ _ _ qq1490 qq1493 qq1493 qq1503
                 have qq1505 := Tropic.X.D.good _ true qq26 false _ _ qq1504 (@Tropic.Step.square qq16 qq1489 _ qq1490)
                 have qq1506 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1291 qq195
                 have qq1507 := @Cash.Proof.preR _ (Tropic.X.NF.setup qq16) qq3 _ _ _ 1 qq74
                 have qq1508 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq1507 rfl
                 have qq1509 := @Cash.Proof.mulR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq175) qq568 qq568 qq189 qq191 qq195 qq1508 qq184 qq192
                 have qq1510 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq1292 qq1509 qq1506
                 have qq1511 := Tropic.X.NF.mul _ _ _ _ _ _ _ rfl qq1493 qq202 qq1510
                 have qq1512 := Tropic.Step.prod_sign _ _ _ _ rfl false false (Tropic.Op.minX qq16 qqi5 qq3) (Tropic.Op.minY qq16 qqi5 qq3)
                 have qq1514 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq493 rfl
                 have qq1515 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq533 qq532
                 have qq1516 := @Cash.Proof.mulL (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq36 qq568 qq920 qq533 qq532 qq539 qq1514 qq549 qq1515
                 have qq1517 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq539 qq515
                 let qq1518 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq515 qq539
                 have qq1519 := @Cash.Proof.mulR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq920 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq486) qq1092 qq539 qq515 qq1518 qq1516 qq513 qq1517
                 have qq1520 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1518 qq83
                 have qq1521 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq1519 qq81 qq1520
                 let qq1522 := Tropic.Op.mul qq16 qq5 qq573
                 have qq1523 := Tropic.X.NF.mul _ _ _ qq1522 _ _ _ rfl qq94 qq577 qq1521
                 have qq1526 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq538 qq1518
                 have qq1527 := @Cash.Proof.right0 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq83 qq1518 qq23 qq538 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq538 qq1518) qq537 qq1526
                 have qq1528 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq545 qq1518
                 have qq1529 := @Cash.Proof.right0 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq538 qq1518 qq101 qq545 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq545 qq1518) qq546 qq1528
                 have qq1531 := @Eq.refl (NSA.Obj.El qq2) (Tropic.Op.mul qq16 qq198 qq198)
                 have qq1532 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq188 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                 have qq1533 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq446 qq191
                 have qq1534 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1328 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq446 qq191)
                 have qq1535 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1532 qq1533 qq1534
                 have qq1536 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq1295 qq1509 qq1535
                 have qq1537 := Tropic.X.NF.mul _ _ _ _ _ _ _ qq1531 qq202 qq202 qq1536
                 have qq1539 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq188 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                 have qq1540 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1305 qq206 qq143
                 have qq1541 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1328 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq446 qq191) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)
                   (⟨2, 0, 0⟩) qq188) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1309 qq208) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                   (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq1539 qq1540 qq143
                 have qq1544 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq526 qq1171 qq143
                 have qq1545 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq552 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have qq1546 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq624 qq500 qq553 qq532 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                   (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq1545 qq530 qq143
                 let qq1547 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq528 qq1018
                 have qq1548 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq563 qq627 qq1547 qq562 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                   (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq1544 qq1546 qq143
                 have qq1549 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq212 qq1548 qq143
                 have qq1551 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq232 qq32
                 let qq1552 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq32 qq232
                 have qq1553 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq660 qq1552
                 have qq1554 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1551 qq1553
                 have qq1555 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq562 qq673
                 let qq1556 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq562 qq673
                 have qq1557 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1547 qq1556
                 have qq1558 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1555 qq1557
                 let qq1559 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1547 qq1556
                 have qq1560 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq660 qq1552) qq1559
                 have qq1561 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1554 qq1558 qq1560
                 let qq1562 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨2, 0, 0⟩) qq188) (@Cash.Proof.node (NSA.Obj.El qq2)
                   (Tropic.X.NF.setup qq16) qq1309 qq208)
                 have qq1563 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1562 qq232
                 let qq1564 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1562 qq232
                 have qq1565 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq32 qq1564
                 have qq1566 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1563 qq1565
                 let qq1567 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq32 qq1564
                 have qq1568 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq660 qq1567
                 have qq1569 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1566 qq1568
                 have qq1570 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq660 qq1567) qq1559
                 have qq1571 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1569 qq1570
                 have qq1573 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq77 qq1562
                 let qq1574 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq77 qq1562
                 have qq1575 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1574 qq341
                 have qq1576 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1573 qq339 qq1575
                 let qq1577 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1574 qq341
                 have qq1578 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq101 qq1577
                 have qq1579 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1576 qq1578
                 let qq1580 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq101 qq1577
                 have qq1581 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq347 qq1580
                 have qq1582 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq728 qq1579 qq1581
                 let qq1583 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq347 qq1580
                 have qq1584 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq660 qq1583
                 have qq1585 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1582 qq1584
                 have qq1586 := @Cash.Proof.azl (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1018
                 have qq1587 := @Cash.Proof.right0 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq528 qq1018 qq511 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq1018 qq526 qq1586
                 have qq1588 := @Cash.Proof.left1 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq509 qq511 qq1547 qq1018 qq1136 qq1587 qq1135
                 have qq1589 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq499 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                 let qq1590 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 2, 0⟩) qq499
                 have qq1591 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq553 qq1590
                 have qq1592 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1589 qq1591
                 let qq1593 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq553 qq1590
                 have qq1594 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1593 qq533
                 have qq1595 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1592 qq1594
                 let qq1596 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1593 qq533
                 have qq1597 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1596 qq673
                 have qq1598 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1595 qq1597
                 let qq1599 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1596 qq673
                 have qq1600 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1136 qq1599
                 have qq1601 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1588 qq1598 qq1600
                 have qq1602 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq660 qq1583) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1136 qq1599)
                 have qq1603 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1585 qq1601 qq1602
                 have qq1604 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq627 qq1294
                 have qq1605 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq16) qqi2 _ _ _ 1 qq435
                 have qq1606 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq1605 rfl
                 have qq1607 := @Cash.Proof.mulR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq175) qq568 qq869 qq624 qq500 qq627 qq1606 qq868 qq625
                 have qq1608 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq1607 qq1295 qq1604
                 have qq1609 := Tropic.X.NF.mul _ _ _ _ _ _ _ rfl qq878 qq202 qq1608
                 have qq1610 := Tropic.Step.prod_sign _ _ _ _ rfl false false (Tropic.Op.maxX qq16 qqi2 (-qqi5)) (Tropic.Op.minY qq16 qqi5 qq3)
                 have qq1611 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1328 qq446
                 let qq1612 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1328 qq446
                 have qq1613 := @Cash.Proof.left0 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq189 qq446 qq189 qq1328 qq1612 qq1532 qq1611
                 have qq1614 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1612 qq180
                 have qq1615 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1613 qq1614
                 have qq1616 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq499 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                 let qq1617 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨2, 0, 0⟩) qq499
                 have qq1618 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq624 qq1617
                 have qq1619 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1616 qq1618
                 let qq1620 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq624 qq1617
                 have qq1621 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1620 qq498
                 have qq1622 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1619 qq1621
                 let qq1623 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1612 qq180
                 let qq1624 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1620 qq498
                 have qq1625 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1623 qq1624
                 have qq1626 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1615 qq1622 qq1625
                 have qq1629 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq819 qq1623
                 let qq1630 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq812 qq815
                 let qq1631 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq819 qq1623
                 have qq1632 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1630 qq1631
                 have qq1633 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1629 qq1632
                 have qq1634 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq830 qq1624
                 let qq1635 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq826 qq527
                 let qq1636 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1624 qq830
                 have qq1637 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1635 qq1636
                 have qq1638 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1634 qq1637
                 have qq1639 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1630 qq1631) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1635 qq1636)
                 have qq1640 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1633 qq1638 qq1639
                 have qq1641 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) qq941 rfl
                 have qq1642 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) qq943 rfl
                 let qq1643 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 1⟩) qq771
                 have qq1644 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1643 qq604
                 have qq1645 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq1642 qq601 qq1644
                 let qq1646 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1643 qq604
                 have qq1647 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq994 qq1646
                 have qq1648 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq1641 qq1645 qq1647
                 have qq1649 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq585 qq1001
                 have qq1650 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) qq955 rfl
                 have qq1651 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq589 qq1650 qq999
                 have qq1652 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq583 qq1651 qq1649
                 have qq1653 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq994 qq1646) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq585 qq1001)
                 have qq1654 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq1648 qq1652 qq1653
                 have qq1655 := @Eq.refl (NSA.Obj.El qq2) (Tropic.Op.mul qq16 qq475 qq573)
                 have qq1656 := Tropic.Step.prod_sign _ _ _ _ qq1655 false false (Tropic.Op.maxX qq16 qqi2 (-qqi5)) (Tropic.Op.maxX qq16 qq476 qq478)
                 have qq1657 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ qq26 false _ _ qq939 qq1656) qq1654
                 have qq1658 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) qq941 rfl
                 have qq1659 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1643 qq637
                 let qq1660 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1643 qq637
                 have qq1661 := @Cash.Proof.mulR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq772 qq180 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 1⟩) (@Cash.Proof.eps (NSA.Obj.El qq2)
                   (Tropic.X.NF.setup qq16))) qq1643 qq637 qq1660 qq1642 qq635 qq1659
                 have qq1662 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq949 qq1660
                 have qq1663 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq1658 qq1661 qq1662
                 have qq1664 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq585 qq960
                 have qq1665 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) qq955 rfl
                 have qq1666 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq641 qq1665 qq957
                 have qq1667 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq583 qq1666 qq1664
                 have qq1668 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq949 qq1660) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq585 qq960)
                 have qq1669 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq1663 qq1667 qq1668
                 have qq1670 := @Eq.refl (NSA.Obj.El qq2) (Tropic.Op.mul qq16 qq475 qq520)
                 have qq1671 := Tropic.Step.prod_sign _ _ _ _ qq1670 false false (Tropic.Op.maxX qq16 qqi2 (-qqi5)) (Tropic.Op.maxY qq16 qq476 qq478)
                 have qq1672 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ qq26 false _ _ qq987 qq1671) qq1669
                 let qq1673 := Tropic.Op.mul qq16 qqi4 qq573
                 have qq1674 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq1058 rfl
                 have qq1675 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq1052 rfl
                 have qq1676 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq778 qq830
                 have qq1677 := @Cash.Proof.mulR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq920 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq486) qq1056 qq778 qq830 (@Cash.Proof.node (NSA.Obj.El qq2)
                   (Tropic.X.NF.setup qq16) qq778 qq830) qq1675 qq1054 qq1676
                 have qq1678 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq778 qq830) qq741
                 have qq1679 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq1677 qq1674 qq1678
                 have qq1680 := Tropic.X.NF.mul _ qqi4 _ qq1673 _ _ _ (@Eq.refl (NSA.Obj.El qq2) qq1673) (Tropic.X.NF.atom qq16 qqi4) qq577 qq1679
                 let qq1684 := Tropic.Step.two qq16
                 have qq1686 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq144 qq206 qq143
                 have qq1687 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq78 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                 have qq1688 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1188 qq1189 qq1157 qq337 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                   (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq1686 qq1687 qq143
                 have qq1690 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1161 qq101
                 have qq1692 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1164 qq347
                 have qq1702 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1067 qq91 qq143
                 have qq1703 := Tropic.X.D.good _ true qq5 false _ _ qq878 (Tropic.Op.maxX qq16 qqi2 (-qqi5))
                 let qq1704 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq73
                 have qq1705 := @Cash.Proof.azl (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1704
                 have qq1706 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1067 qq1705
                 have qq1707 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq869 qq1704
                 have qq1708 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1706 qq1707
                 have qq1711 := Tropic.X.D.good _ true qq5 false _ _ qq577 (Tropic.Op.maxX qq16 qq476 qq478)
                 have qq1712 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq569 qq1056
                 have qq1713 := @Cash.Proof.azr (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq920
                 have qq1714 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1079 qq1713
                 have qq1715 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq920 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1056 qq569)
                 have qq1716 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1714 qq1712 qq1715
                 have qq1717 := @Cash.Proof.azl (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq569
                 have qq1718 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq679 qq1717
                 have qq1719 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq920 qq569
                 have qq1720 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1718 qq1719
                 have qq1722 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1704 qq569
                 have qq1723 := @Cash.Proof.azl (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq569 qq1704)
                 have qq1724 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq482 qq1722 qq1723
                 have qq1725 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq73 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have qq1726 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq41 qq1725 qq143
                 have qq1735 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq949 qq741
                 let qq1736 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq949 qq741
                 have qq1737 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1736 qq1660
                 have qq1738 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1735 qq1737
                 have qq1739 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq585 qq778
                 have qq1740 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq960 qq830
                 let qq1741 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq778 qq585
                 let qq1742 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq960 qq830
                 have qq1743 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1741 qq1742
                 have qq1744 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1739 qq1740 qq1743
                 have qq1745 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1736 qq1660) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1741 qq1742)
                 have qq1746 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1738 qq1744 qq1745
                 have qq1748 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq705 qq1029
                 have qq1749 := @Cash.Proof.azl (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq830
                 have qq1750 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq497 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                 have qq1751 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq708 qq1750 qq143
                 have qq1752 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1751 qq1749
                 have qq1753 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq585 qq1001 qq1741 qq1742 qq1030 qq830 qq1119 qq1748 qq1752 qq1118
                 have qq1754 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq917 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                 have qq1755 := @Cash.Proof.azl (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq741
                 have qq1756 := @Cash.Proof.right0 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq949 qq741 qq994 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq741 qq1754 qq1755
                 have qq1757 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq771 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
                 have qq1758 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq179 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                 have qq1759 := @Cash.Proof.azr (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq772
                 have qq1760 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1643 qq604 qq1643 qq637 qq772 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq772 qq1757 qq1758 qq1759
                 have qq1761 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq741 qq772
                 have qq1762 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq994 qq1646 qq1736 qq1660 qq741 qq772 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq741 qq772) qq1756 qq1760 qq1761
                 have qq1763 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq741 qq772) qq1119
                 have qq1764 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1762 qq1753 qq1763
                 have qq1765 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq740 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have qq1766 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1765 qq1126
                 have qq1767 := @Cash.Proof.azl (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1623
                 have qq1768 := @Cash.Proof.left0 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq819 qq1623 qq772 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq1623 qq1128 qq1767
                 have qq1769 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq815 qq1623
                 have qq1770 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1630 qq1631 qq741 qq772 qq815 qq1623 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq815 qq1623) qq1766 qq1768 qq1769
                 have qq1771 := @Cash.Proof.azl (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq723
                 have qq1772 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq826 qq527 qq778 qq559 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq723 qq723 qq1133 qq722 qq1771
                 have qq1773 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1624 qq1141
                 let qq1774 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1624 qq1141
                 have qq1775 := @Cash.Proof.left1 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1624 qq830 qq830 qq1141 qq1774 qq1140 qq1773
                 have qq1776 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq723 qq1774
                 have qq1777 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1772 qq1775 qq1776
                 have qq1778 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq815 qq1623) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq723 qq1774)
                 have qq1779 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1770 qq1777 qq1778
                 have qq1781 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq188 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                 have qq1782 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq445 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have qq1783 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1782 qq1154
                 have qq1784 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨2, 0, 0⟩) qq188) (@Cash.Proof.node (NSA.Obj.El qq2)
                   (Tropic.X.NF.setup qq16) qq1309 qq208) qq1328 qq446 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq208 qq208 qq1781 qq1783 qq1154
                 have qq1785 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1784 qq1156
                 have qq1786 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1785 qq1152 qq1159
                 have qq1787 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1786 qq1162
                 have qq1788 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1787 qq1165
                 have qq1789 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq801 qq1788 qq1168
                 have qq1790 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq558 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have qq1791 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq509 qq1018 qq527 qq559 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                   (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq525 qq1790 qq143
                 have qq1792 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq552 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have qq1793 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq499 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                 have qq1794 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq553 qq1590 qq624 qq1617 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                   (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq1792 qq1793 qq143
                 have qq1795 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1593 qq533 qq1620 qq498 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                   (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq1794 qq1174 qq143
                 have qq1796 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1596 qq673 qq1624 qq1141 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                   (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq1795 qq1176 qq143
                 have qq1797 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1136 qq1599 qq723 qq1774 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                   (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq1791 qq1796 qq143
                 have qq1798 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1789 qq1797 qq1179
                 let qq1803 := Tropic.Op.mul qq16 qq1489 qq5
                 have qq1805 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1319 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq191 qq129)
                 have qq1806 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq1320 qq1185 qq1805
                 have qq1807 := Tropic.X.NF.mul _ _ _ _ _ _ _ (@Eq.refl (NSA.Obj.El qq2) qq1803) qq1493 qq94 qq1806
                 have qq1809 := @Cash.Proof.epsL (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq190
                 have qq1810 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 3, 0⟩) (⟨1, 0, 0⟩) (⟨0, 3, 0⟩) qq1809 rfl
                 have qq1811 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 3, 0⟩) (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) qq602 rfl
                 let qq1812 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 3, 0⟩) qq190
                 let qq1813 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨3, 0, 0⟩) qq78
                 have qq1814 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1812 qq1813
                 have qq1815 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq1810 qq1811 qq1814
                 have qq1816 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 3, 0⟩) (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) qq302 rfl
                 have qq1817 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨0, 3, 0⟩) (⟨1, 0, 0⟩) (⟨0, 3, 0⟩) qq304 rfl
                 let qq1818 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨3, 0, 0⟩) qq254
                 let qq1819 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 3, 0⟩) qq284
                 have qq1820 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1818 qq1819
                 have qq1821 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq1816 qq1817 qq1820
                 have qq1822 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1812 qq1813) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1818 qq1819)
                 have qq1823 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq1815 qq1821 qq1822
                 have qq1824 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq190 (⟨1, 0, 0⟩) (⟨0, 3, 0⟩) (⟨0, 2, 0⟩) rfl
                 let qq1825 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 2, 0⟩) qq190
                 have qq1826 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq189 qq1825
                 have qq1827 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1824 qq1826
                 let qq1828 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq189 qq1825
                 have qq1829 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1828 qq1813
                 have qq1830 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1827 qq1829
                 have qq1831 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq254 (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                 have qq1832 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq306 qq277
                 let qq1833 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq306 qq277
                 have qq1834 := @Cash.Proof.left0 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq276 qq277 qq1818 qq306 qq1833 qq1831 qq1832
                 have qq1835 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1833 qq1819
                 have qq1836 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1834 qq1835
                 have qq1837 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1828 qq1813) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1833 qq1819)
                 have qq1838 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1830 qq1836 qq1837
                 have qq1840 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq190 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                 have qq1841 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq189 qq208
                 let qq1842 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq189 qq208
                 have qq1843 := @Cash.Proof.right1 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq189 qq1825 qq191 qq208 qq1842 qq1840 qq1841
                 have qq1844 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1842 qq1813
                 have qq1845 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1843 qq1844
                 let qq1846 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1842 qq1813
                 have qq1847 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq439 qq1846
                 have qq1848 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1845 qq1847
                 have qq1849 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq254 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                 have qq1850 := @Cash.Proof.azl (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq277
                 have qq1851 := @Cash.Proof.right0 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq306 qq277 qq1334 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq277 qq1849 qq1850
                 have qq1852 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq277 qq1819
                 let qq1853 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq277 qq1819
                 have qq1854 := @Cash.Proof.right0 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1833 qq1819 qq1334 qq277 qq1853 qq1851 qq1852
                 have qq1855 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq439 qq1846) qq1853
                 have qq1856 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1848 qq1854 qq1855
                 have qq1857 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq77 qq1842
                 have qq1858 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq78 (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                 let qq1859 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq77 qq1842
                 let qq1860 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨4, 0, 0⟩) qq78
                 have qq1861 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1859 qq1860
                 have qq1862 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1857 qq1858 qq1861
                 let qq1863 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1859 qq1860
                 have qq1864 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1484 qq1863
                 have qq1865 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1862 qq1864
                 let qq1866 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1484 qq1863
                 have qq1867 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq439 qq1866
                 have qq1868 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1865 qq1867
                 have qq1869 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq86 qq1853
                 have qq1870 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq439 qq1866) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq86 qq1853)
                 have qq1871 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1868 qq1869 qq1870
                 have qq1873 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq1316 rfl
                 have qq1874 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq16) qqi5 _ _ _ 1 qq60
                 have qq1875 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq1874 rfl
                 let qq1876 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi5 (nat_lit 1) qq42
                 let qq1877 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq1876
                 have qq1878 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1877 qq285
                 have qq1879 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq1875 qq1873 qq1878
                 have qq1880 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq424 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1877 qq285)
                 have qq1881 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq464 qq1879 qq1880
                 have qq1882 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq68 qq79
                 let qq1883 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq68 qq79
                 have qq1884 := @Cash.Proof.mulR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq43 qq569 qq568 qq68 qq79 qq1883 qq64 qq76 qq1882
                 have qq1885 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq57 qq1883
                 have qq1886 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq53 qq1884 qq1885
                 have qq1887 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq424 qq1883
                 have qq1888 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1877 qq57
                 let qq1889 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1877 qq57
                 have qq1890 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1889 qq285
                 have qq1891 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1888 qq1890
                 have qq1892 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq424 qq1883) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1889 qq285)
                 have qq1893 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1887 qq1891 qq1892
                 have qq1894 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq1881 qq1886 qq1893
                 have qq1895 := Tropic.X.NF.mul _ _ _ _ _ _ _ rfl qq1493 qq48 qq1894
                 let qq1920 := Tropic.Op.mul qq16 qq5 qq7
                 have qq1926 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq206 qq145 qq143
                 have qq1927 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1302 qq1369 qq143
                 have qq1928 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq191 qq129) qq1319 (@Cash.Proof.node (NSA.Obj.El qq2)
                   (Tropic.X.NF.setup qq16) qq208 qq79) qq288 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2)
                   (Tropic.X.NF.setup qq16)) qq1926 qq1927 qq143
                 have qq1930 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1156 qq336 qq1159
                 have qq1931 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq82 qq1161
                 have qq1932 := @Cash.Proof.left1 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq82 qq83 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq208 qq79) qq1161 (@Cash.Proof.node (NSA.Obj.El qq2)
                   (Tropic.X.NF.setup qq16) qq82 qq1161) qq1930 qq1931
                 have qq1933 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq82 qq1161) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq86 qq288)
                 have qq1934 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1932 qq289 qq1933
                 have qq1939 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq274 qq402 qq143
                 have qq1940 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq86 qq288 qq162 qq1319 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                   (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq155 qq1939 qq143
                 let qq1941 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq162 qq1319
                 have qq1943 := Tropic.X.NF.mul _ _ _ qq1920 _ _ _ rfl qq94 (Tropic.X.NF.atom qq16 qq7) qq70
                 have qq1944 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq67 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have qq1945 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 let qq1946 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq67
                 let qq1947 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq65
                 have qq1948 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq68 qq66 qq1946 qq1947 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                   (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq1944 qq1945 qq143
                 let qq1950 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1946 qq1947
                 have qq1951 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1950 qq1941
                 have qq1952 := @Cash.Proof.azl (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1161
                 have qq1953 := @Cash.Proof.left0 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq82 qq1161 qq1950 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq1161 qq1948 qq1952
                 have qq1954 := @Cash.Proof.azr (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1161
                 have qq1955 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq82 qq1161) (@Cash.Proof.node (NSA.Obj.El qq2)
                   (Tropic.X.NF.setup qq16) qq86 qq288) qq1950 qq1941 qq1161 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq1161 qq1953 qq1940 qq1954
                 have qq1957 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1162 qq1165
                 have qq1958 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq101 qq347
                 have qq1959 := Tropic.X.D.plus qq16 true qq26 qq101 qq347 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq347 qq101) qq103 (Tropic.X.D.plus _ _ _ _ _ _ qq27 qq33 qq728) qq1958
                 have qq1967 := Tropic.X.D.good _ true qq7 false _ _ (@Tropic.X.NF.sub qq16 qq7 qq104 _ qq43 _ qq43 (@Tropic.Op.subRow qq16 qq7 qq104) (Tropic.X.NF.atom qq16 qq7) (@Eq.refl (NSA.Obj.El qq2) qq104) qq44) (Tropic.Op.maxY qq16
                   (qqi1 - qqi3) qq104)
                 have qq1968 := Tropic.X.D.donePos _ _ _ _ qq1967 (Tropic.X.NF.atom qq16 qq7)
                 have qq1969 := Tropic.Step.prod_sign _ _ _ _ rfl false _ (Tropic.Op.minY qq16 qqi5 qq3) qq1968
                 have qq1970 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have qq1972 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq42 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have qq1977 := @Eq.refl (NSA.Obj.El qq2) (Tropic.Op.mul qq16 qq1489 qq89)
                 have qq1980 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq78 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have qq1981 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq68 qq79 qq1946 qq129 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                   (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq1944 qq1980 qq143
                 have qq1982 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq424 qq1883 qq379 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1946 qq129) (@Cash.Proof.z (NSA.Obj.El qq2)
                   (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq1364 qq1981 qq143
                 have qq1983 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1876 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 let qq1984 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq1876
                 have qq1985 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1877 qq57 qq1984 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq56) (@Cash.Proof.z (NSA.Obj.El qq2)
                   (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq1983 qq152 qq143
                 have qq1986 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1985 qq402 qq143
                 have qq1987 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1982 qq1986 qq143
                 have qq1988 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq123 qq129
                 have qq1989 := @Cash.Proof.mulR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq21 qq36 qq568 qq123 qq129 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq123 qq129) qq119 qq127 qq1988
                 have qq1990 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq57 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq123 qq129)
                 have qq1991 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq53 qq1989 qq1990
                 have qq1992 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq424 qq123
                 let qq1993 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq424 qq123
                 have qq1994 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1993 qq129
                 have qq1995 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1992 qq1994
                 have qq1996 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq428 qq57
                 let qq1997 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq57 qq428
                 have qq1998 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1997 qq406
                 have qq1999 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1996 qq1998
                 have qq2000 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1993 qq129) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1997 qq406)
                 have qq2001 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1995 qq1999 qq2000
                 have qq2002 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq1346 qq1991 qq2001
                 have qq2003 := Tropic.X.NF.mul _ _ _ _ _ _ _ rfl qq1493 qq114 qq2002
                 have qq2004 := @Eq.refl (NSA.Obj.El qq2) (Tropic.Op.mul qq16 qq1489 qq138)
                 have qq2005 := Tropic.Step.prod_sign _ _ _ _ qq2004 false false (Tropic.Op.minX qq16 qqi5 qq3) (Tropic.Op.maxX qq16 qq9 qq104)
                 have qq2006 := @Cash.Proof.epsR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq42
                 have qq2007 := @Cash.Proof.preR _ (Tropic.X.NF.setup qq16) qqi1 _ _ _ 1 qq2006
                 have qq2008 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq2007 rfl
                 have qq2009 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq101 qq1947
                 have qq2010 := @Cash.Proof.mulR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq43 qq569 qq43 qq101 qq1947 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1947 qq101) qq99 qq2008 qq2009
                 have qq2011 := @Cash.Proof.preR _ (Tropic.X.NF.setup qq16) qqi3 _ _ _ 1 qq2006
                 have qq2012 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq2011 rfl
                 let qq2013 := @Cash.Proof.pre (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qqi3 (nat_lit 1) qq42
                 let qq2014 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq2013
                 have qq2015 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq2014 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1947 qq101)
                 have qq2016 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq2012 qq2010 qq2015
                 let qq2017 := Tropic.Op.mul qq16 qq7 qq89
                 have qq2018 := Tropic.X.NF.mul _ qq7 _ qq2017 _ _ _ rfl (Tropic.X.NF.atom qq16 qq7) qq48 qq2016
                 have qq2019 := Tropic.Step.prod_sign _ _ qq89 qq2017 rfl _ false qq1968 (Tropic.Op.maxX qq16 (qqi1 - qqi3) qq104)
                 have qq2020 := Tropic.X.D.good qq16 true qq26 false qq2017 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1947 qq101) qq2014) qq2018 qq2019
                 have qq2021 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq129 qq101
                 let qq2022 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq101 qq129
                 have qq2023 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1947 qq2022
                 have qq2024 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq2021 qq2023
                 let qq2025 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1947 qq2022
                 have qq2026 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1993 qq2025
                 have qq2027 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq2024 qq2026
                 have qq2028 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq428 qq2014
                 let qq2029 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq2014 qq428
                 have qq2030 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq57 qq2029
                 have qq2031 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq2028 qq2030
                 let qq2032 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq57 qq2029
                 have qq2033 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq2032 qq406
                 have qq2034 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq2031 qq2033
                 have qq2035 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1993 qq2025) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq2032 qq406)
                 have qq2036 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq2027 qq2034 qq2035
                 have qq2037 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ qq26 false _ _ qq2003 qq2005) qq2020 qq2036
                 have qq2038 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq399 qq1431
                 have qq2039 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1946 qq1947
                 have qq2040 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq101 qq1189
                 let qq2041 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq101 qq1189
                 have qq2042 := @Cash.Proof.right1 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq101 qq129 qq129 qq1189 qq2041 qq1187 qq2040
                 have qq2043 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1950 qq2041
                 have qq2044 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq2039 qq2042 qq2043
                 let qq2045 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1950 qq2041
                 have qq2046 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq123 qq2045
                 have qq2047 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq2038 qq2044 qq2046
                 have qq2048 := @Cash.Proof.azr (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1984
                 have qq2049 := @Cash.Proof.left1 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1984 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq56) qq57 (@Cash.Proof.z (NSA.Obj.El qq2)
                   (Tropic.X.NF.setup qq16)) qq1984 qq359 qq2048
                 have qq2050 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq2014 qq1335
                 let qq2051 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq2014 qq1335
                 have qq2052 := @Cash.Proof.right1 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq2014 qq428 qq428 qq1335 qq2051 qq1447 qq2050
                 have qq2053 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1984 qq2051
                 have qq2054 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq2049 qq2052 qq2053
                 let qq2055 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1984 qq2051
                 have qq2056 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq2055 qq406
                 have qq2057 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq2054 qq2056
                 have qq2058 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq123 qq2045) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq2055 qq406)
                 have qq2059 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq2047 qq2057 qq2058
                 have qq2061 := @Eq.refl (NSA.Obj.El qq2) (Tropic.Op.mul qq16 qq1489 qq10)
                 have qq2062 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq406 qq123
                 have qq2063 := @Cash.Proof.mulL (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq263) qq568 qq21 qq406 qq123 (@Cash.Proof.node (NSA.Obj.El qq2)
                   (Tropic.X.NF.setup qq16) qq123 qq406) qq1342 qq119 qq2062
                 have qq2064 := Tropic.X.NF.mul _ _ _ _ _ _ _ qq2061 qq1493 (Tropic.X.NF.atom qq16 qq10) qq2063
                 have qq2066 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq147 qq1371 qq143
                 have qq2069 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1941 qq385
                 have qq2070 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq149 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1941 qq385)
                 have qq2071 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq2069 qq2070
                 have qq2072 := @Eq.refl (NSA.Obj.El qq2) (Tropic.Op.mul qq16 qq454 qq1489)
                 have qq2073 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq277 qq189
                 have qq2074 := @Cash.Proof.mulR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq263) qq568 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)
                   (⟨1, 0, 0⟩) qq175) qq277 qq189 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq189 qq277) qq442 qq187 qq2073
                 have qq2075 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq439 qq189
                 have qq2076 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq276 qq277
                 have qq2077 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq439 qq189) qq1291
                 have qq2078 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq2075 qq2076 qq2077
                 have qq2079 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ qq1495 qq2074 qq2078
                 have qq2080 := Tropic.X.NF.mul _ _ _ _ _ _ _ qq2072 qq460 qq1493 qq2079
                 have qq2082 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq438 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have qq2083 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq2082 qq205 qq143
                 have qq2084 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq439 qq189) qq1291 (@Cash.Proof.node (NSA.Obj.El qq2)
                   (Tropic.X.NF.setup qq16) qq466 qq207) qq258 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2)
                   (Tropic.X.NF.setup qq16)) qq2083 qq1304 qq143
                 let qq2086 := Tropic.Op.mul qq16 qq7 qq261
                 have qq2087 := @Cash.Proof.preR _ (Tropic.X.NF.setup qq16) qqi5 _ _ _ 1 qq2006
                 have qq2088 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq16) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq2087 rfl
                 have qq2089 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq2014 qq1984
                 have qq2090 := @Cash.Proof.mulR (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq34) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)
                   (⟨0, 1, 0⟩) qq263) qq43 qq2014 qq1984 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1984 qq2014) qq2012 qq2088 qq2089
                 have qq2091 := Tropic.X.NF.mul _ qq7 _ qq2086 _ _ _ (@Eq.refl (NSA.Obj.El qq2) qq2086) (Tropic.X.NF.atom qq16 qq7) qq267 qq2090
                 have qq2092 := Tropic.Step.prod_sign _ _ _ qq2086 rfl _ _ qq1968 qq269
                 have qq2093 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1876 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have qq2094 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq2013 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 let qq2095 := @Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨0, 1, 0⟩) qq2013
                 have qq2096 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1984 qq2014 qq1877 qq2095 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16))
                   (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq2093 qq2094 qq143
                 have qq2097 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ qq26 true _ _ qq2091 qq2092) qq2096
                 have qq2098 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq258 qq2095
                 let qq2099 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq2095 qq258
                 have qq2100 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1877 qq2099
                 have qq2101 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq2098 qq2100
                 have qq2102 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq466 qq207) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1877 qq2099)
                 have qq2103 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq2101 qq2102
                 have qq2104 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq162 qq1877
                 have qq2105 := @Cash.Proof.azl (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq253
                 have qq2106 := @Cash.Proof.right0 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq255 qq253 qq276 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq253 qq1302 qq2105
                 have qq2107 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq253 qq428
                 let qq2108 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq253 qq428
                 have qq2109 := @Cash.Proof.left0 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq276 qq428 qq258 qq253 qq2108 qq2106 qq2107
                 have qq2110 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq2095 qq2108
                 have qq2111 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq2109 qq2110
                 let qq2112 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1877 qq162
                 let qq2113 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq2095 qq2108
                 have qq2114 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq2112 qq2113
                 have qq2115 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq2104 qq2111 qq2114
                 let qq2116 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq2112 qq2113
                 have qq2117 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq2116 qq385
                 have qq2118 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq2115 qq2117
                 have qq2119 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq149 qq466
                 let qq2120 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq466 qq149
                 have qq2121 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq2120 qq207
                 have qq2122 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq2119 qq2121
                 have qq2123 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq2120 qq207) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq2116 qq385)
                 have qq2124 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq2122 qq2118 qq2123
                 have qq2126 := @Cash.Proof.azr (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq466
                 have qq2127 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq147 qq2126
                 have qq2128 := @Cash.Proof.ajs (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1189 qq207
                 let qq2129 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq207 qq1189
                 have qq2130 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq101 qq2129
                 have qq2131 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq2128 qq2130
                 let qq2132 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq101 qq2129
                 have qq2133 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1950 qq2132
                 have qq2134 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq2131 qq2133
                 let qq2135 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1950 qq2132
                 have qq2136 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq466 qq2135
                 have qq2137 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq2127 qq2134 qq2136
                 have qq2138 := @Cash.Proof.azl (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq162
                 have qq2139 := @Cash.Proof.right0 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1877 qq162 qq1984 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq162 qq2093 qq2138
                 have qq2140 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq284 (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                 have qq2141 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq253 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨3, 0, 0⟩) qq284)
                 have qq2142 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq2140 qq2141
                 let qq2143 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq253 (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨3, 0, 0⟩) qq284)
                 have qq2144 := @Cash.Proof.azl (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq2143
                 have qq2145 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq2094 qq2142 qq2144
                 have qq2146 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq162 qq2143
                 have qq2147 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq2139 qq2145 qq2146
                 let qq2148 := @Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq162 qq2143
                 have qq2149 := @Cash.Proof.azr (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq2148
                 have qq2150 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq2147 qq1371 qq2149
                 have qq2151 := @Cash.Proof.aj (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq466 qq2135) qq2148
                 have qq2152 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq2137 qq2150 qq2151
                 have qq2153 := @Cash.Proof.azr (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq32
                 have qq2154 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq1945 qq2153
                 have qq2155 := @Cash.Proof.azl (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq32
                 have qq2156 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq68 qq1474 qq1946 qq1947 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq32 qq32 qq1944 qq2154 qq2155
                 have qq2157 := @Cash.Proof.left1 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq23 qq1477 qq1950 qq32 qq347 qq2156 qq728
                 have qq2158 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq16) _ _ _ _ _ qq205 qq1154
                 have qq2159 := @Cash.Proof.left1 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq77 qq1842 qq207 qq208 qq1157 qq2158 qq1156
                 have qq2160 := @Cash.Proof.aLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq78 (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                 have qq2161 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq1859 qq1860 qq207 qq1189 qq1157 qq337 qq1161 qq2159 qq2160 qq1159
                 have qq2162 := @Cash.Proof.right1 (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq101 qq2129 qq1863 qq1161 qq1164 qq2161 qq1162
                 have qq2163 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq2157 qq2162 qq1165
                 have qq2164 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq2082 qq2163 qq1168
                 have qq2165 := @Cash.Proof.cLeaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq284 (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                 have qq2166 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq1303 qq2165 qq143
                 have qq2167 := @Cash.Proof.both _ (Tropic.X.NF.setup qq16) _ _ _ _ _ _ _ qq155 qq2166 qq143
                 have qq2168 := @Cash.Proof.both (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq439 qq1866) (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq86 qq1853)
                   (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq466 qq2135) qq2148 qq1167 (@Cash.Proof.z (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16)) qq1167 qq2164 qq2167 qq1179
                 have qq2172 := fun (qq1 : ¬qq6 ≤ qq14) => have qq1471 := (fun (qq96 : ¬Tropic.Good qq16 true false qq5) => have qq141 := (Tropic.Step.prod_sign qq16 qq5 qq138 qq139 rfl true false (Tropic.Step.sign_cover _ _ qq96)
                   (Tropic.Op.maxX qq16 qq9 qq104) :); have qq142 := (Tropic.X.D.good qq16 true qq26 true qq139 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node (NSA.Obj.El qq2)
                   (Tropic.X.NF.setup qq16) qq132 qq133) qq86) qq140 qq141 :); have qq165 := (Tropic.X.D.plus _ _ _ _ _ _ qq33 (Tropic.X.D.negate _ _ _ _ _ qq142 qq156) qq164 :); have qq204 := (Tropic.Step.prod_sign _ _ _ _ rfl false true
                   (Tropic.Op.minY qq16 qqi5 qq3) (Tropic.Step.sign_cover _ _ qq96) :); have qq214 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ qq26 true _ _ qq203 qq204) qq213 :); have qq241 := (Tropic.X.D.plus _ _ _ _ _ _ qq214
                   (Tropic.X.D.good _ _ qq26 false _ _ qq227 qq230) qq240 :); have qq293 := (Tropic.Step.prod_sign _ qq5 _ qq291 rfl true _ (Tropic.Step.sign_cover _ _ qq96) qq269 :); have qq312 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
                   (Tropic.X.D.good _ _ qq26 false _ _ qq292 qq293) qq311 :); have qq333 := (Tropic.X.D.plus _ _ _ _ _ _ qq241 (Tropic.X.D.plus _ _ _ _ _ _ qq280 qq312 qq328) qq332 :); have qq371 := (Tropic.X.D.plus _ _ _ _ _ _
                   (Tropic.X.D.plus _ _ _ _ _ _ qq103 qq165 qq174) qq333 qq370 :); have qq523 := (Tropic.Step.prod_sign qq16 qq5 qq520 qq521 rfl true false (Tropic.Step.sign_cover _ _ qq96) (Tropic.Op.maxY qq16 qq476 qq478) :);
                   have qq524 := (Tropic.X.D.good qq16 true qq26 true qq521 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq133 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq515 qq514)) qq522 qq523 :);
                   have qq543 := (Tropic.X.D.plus _ _ _ _ _ _ qq27 (Tropic.X.D.negate _ _ _ _ _ qq524 qq536) qq542 :); have qq717 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ qq214 qq611 qq622)
                   (Tropic.X.D.plus _ _ _ _ _ _ qq653 qq683 qq693) qq716 :); have qq734 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ qq103 qq543 qq548) qq717 qq733 :); have qq751 := (Tropic.Step.prod_sign _ qq5 _ qq748
                   (@Eq.refl (NSA.Obj.El qq2) qq748) true _ (Tropic.Step.sign_cover _ _ qq96) qq750 :); have qq752 := (Tropic.X.D.good qq16 true qq26 false qq748 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.node
                   (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq741 qq743) qq515) qq749 qq751 :); have qq835 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ qq752 qq768) qq809 qq834 :); have qq1222 := (fun
                   (qq474 : Tropic.Good qq16 false false qq475) => have qq880 := (Tropic.Step.of_zero _ _ false (@Tropic.Step.prod_left qq16 qq475 qq5 _ qq876 qq474) :); have qq885 := (Tropic.X.D.plus _ _ _ _ _ _ qq863
                   (Tropic.X.D.good _ _ qq26 _ _ _ qq879 qq880) qq884 :); have qq940 := (Tropic.Step.of_zero _ _ true (@Tropic.Step.prod_left qq16 qq475 qq573 _ rfl qq474) :); have qq965 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
                   (Tropic.X.D.good _ _ qq26 _ _ _ qq939 qq940) qq964 :); have qq988 := (Tropic.Step.of_zero _ _ true (@Tropic.Step.prod_left qq16 qq475 qq520 _ rfl qq474) :); have qq1006 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
                   (Tropic.X.D.good _ _ qq26 _ _ _ qq987 qq988) qq1005 :); have qq1035 := (Tropic.Step.of_zero _ _ false (@Tropic.Step.prod_left qq16 qq475 qq677 _ qq1023 qq474) :); have qq1050 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
                   (Tropic.X.D.good _ _ qq26 _ _ _ qq1034 qq1035) qq1049 :); have qq1066 := (Tropic.X.D.good qq16 true qq5 true qq475 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq869 (@Cash.Proof.leaf (NSA.Obj.El qq2)
                   (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq175)) qq878 (Tropic.Step.of_zero _ _ true qq474) :); have qq1075 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ qq1066 qq1068) qq1069 qq1074 :); have qq1096 := (fun
                   (qq1065 : ¬Tropic.Promo qq16 true qq5 qqi4) => have qq1076 := (Tropic.X.D.lack qq16 qq5 true qqi4 qq1056 (Tropic.X.NF.atom qq16 qqi4) qq1065 :); have qq1090 := (Tropic.X.D.plus _ _ _ _ _ _
                   (Tropic.X.D.negate _ _ _ _ _ qq1076 qq1077) (Tropic.X.D.plus _ _ _ _ _ _ qq1078 qq1081 qq1086) qq1089 :); have qq1095 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ qq1075 qq1090 qq1094) qq94 :);
                   (qq96 qq1095 :) :); have qq1098 := (fun (qq1064 : ¬Tropic.Good qq16 true false qqi4) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq1096) (Tropic.Step.sign_cover _ _ qq1064) :);
                   have qq1099 := (Tropic.Step.prod_sign _ _ qq520 qq1062 rfl _ false (Classical.byContradiction qq1098) (Tropic.Op.maxY qq16 qq476 qq478) :); have qq1112 := (Tropic.X.D.plus _ _ _ _ _ _ qq1050
                   (Tropic.X.D.good _ _ qq26 false _ _ qq1063 qq1099) qq1111 :); have qq1123 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ qq965 qq1006 qq1022) qq1112 qq1122 :); have qq1149 := (Tropic.X.D.plus _ _ _ _ _ _
                   (Tropic.X.D.plus _ _ _ _ _ _ qq835 qq885 qq913) qq1123 qq1148 :); have qq1220 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ qq734 qq1149 qq1180) qq1208 qq1219 :); have qq1221 := (@Iff.mpr _
                   (Tropic.Good qq16 true true qq26) (Tropic.Op.leSub qq16 qq6 qq14) qq1220 :); (qq1 qq1221 :) :); have qq1224 := (Tropic.Step.prod_left _ _ _ _ qq1223 (Tropic.Op.maxComp qq16 qqi2 (-qqi5) qq1222) :);
                   have qq1225 := (Tropic.X.D.good _ _ qq26 _ _ _ qq473 (Tropic.Step.of_zero _ _ false qq1224) :); have qq1254 := (Tropic.X.D.plus _ _ _ _ _ _ qq462 (Tropic.X.D.scale _ _ _ _ _ _ _ _ qq1225 qq1242) qq1253 :);
                   have qq1300 := (Tropic.Step.prod_left _ _ _ _ qq1299 (Tropic.Op.maxComp qq16 qqi2 (-qqi5) qq1222) :); have qq1301 := (Tropic.X.D.good _ _ qq26 _ _ _ qq1298 (Tropic.Step.of_zero _ _ true qq1300) :);
                   have qq1314 := (Tropic.X.D.plus _ _ _ _ _ _ qq1287 (Tropic.X.D.negate _ _ _ _ _ qq1301 qq1307) qq1313 :); have qq1324 := (Tropic.Step.of_zero _ _ false (@Tropic.Step.prod_left qq16 qq454 qq5 _ rfl
                   (Tropic.Op.maxComp qq16 qqi2 (-qqi5) qq1222)) :); have qq1340 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ qq26 _ _ _ qq1323 qq1324) qq1339 :); have qq1363 := (Tropic.Step.of_zero _ _ true
                   (@Tropic.Step.prod_left qq16 qq454 qq138 _ rfl (Tropic.Op.maxComp qq16 qqi2 (-qqi5) qq1222)) :); have qq1374 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ qq26 _ _ _ qq1362 qq1363) qq1373 :);
                   have qq1425 := (Tropic.X.D.plus _ _ _ _ _ _ qq1314 (Tropic.X.D.plus _ _ _ _ _ _ qq1340 qq1374 qq1392) qq1424 :); have qq1458 := (Tropic.X.D.plus _ _ _ _ _ _
                   (Tropic.X.D.plus _ _ _ _ _ _ qq432 qq1254 qq1274) qq1425 qq1457 :); have qq1469 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ qq371 qq1458 qq1468) qq1208 qq1219 :); have qq1470 := (@Iff.mpr _
                   (Tropic.Good qq16 true true qq26) (Tropic.Op.leSub qq16 qq6 qq14) qq1469 :); (qq1 qq1470 :) :); have qq1472 := (Tropic.Step.prod_sign _ _ qq89 qq90 rfl _ false (Classical.byContradiction qq1471) (Tropic.Op.maxX qq16
                   (qqi1 - qqi3) qq104) :); have qq1482 := (Tropic.X.D.plus _ _ _ _ _ _ qq33 (Tropic.X.D.good _ _ qq26 false _ _ qq95 qq1472) qq1481 :); have qq1524 := (Tropic.Step.prod_sign _ _ qq573 qq1522 rfl _ false
                   (Classical.byContradiction qq1471) (Tropic.Op.maxX qq16 qq476 qq478) :); have qq1525 := (Tropic.X.D.good qq16 true qq26 false qq1522 (@Cash.Proof.node (NSA.Obj.El qq2)
                   (Tropic.X.NF.setup qq16) qq83 qq1518) qq1523 qq1524 :); have qq1530 := (Tropic.X.D.plus _ _ _ _ _ _ qq103 (Tropic.X.D.plus _ _ _ _ _ _ qq27 qq1525 qq1527) qq1529 :);
                   have qq1627 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ (Tropic.Op.maxX qq16 qqi2 (-qqi5)) (Classical.byContradiction qq1471) :); have qq1628 := (Tropic.X.D.plus _ _ _ _ _ _
                   (Tropic.X.D.good _ _ qq26 false _ _ qq1609 qq1610) (Tropic.X.D.good _ _ qq26 false _ _ qq879 qq1627) qq1626 :); have qq1696 := (fun (qq1683 : ¬Tropic.Cmp qq16 qq1684 qq26 qq6) =>
                   have qq1685 := (Tropic.X.D.small qq16 true qq26 true qq6 qq1193 qq1194 qq1683 :); have qq1689 := (Tropic.X.D.negate qq16 true qq26 qq1193 qq1161 qq1685 qq1688 :);
                   have qq1691 := (Tropic.X.D.plus qq16 true qq26 qq1161 qq101 qq1164 qq1689 qq103 qq1690 :); have qq1693 := (Tropic.X.D.plus qq16 true qq26 qq1164 qq347 qq1167 qq1691 (Tropic.X.D.plus _ _ _ _ _ _ qq27 qq33 qq728) qq1692 :);
                   have qq1694 := (Tropic.X.D.doneNeg _ _ _ _ _ qq1693 qq1208 qq1219 :); have qq1695 := (@Iff.mpr _ (Tropic.Good qq16 true true qq26) (Tropic.Op.leSub qq16 qq6 qq14) qq1694 :); (qq1 qq1695 :) :); have qq1699 := (fun
                   (qq1697 : Tropic.Good qq16 false false qq26) => have qq1698 := (@Iff.mpr _ (Tropic.Good qq16 true true qq26) (Tropic.Op.leSub qq16 qq6 qq14) (Tropic.Step.of_zero _ _ true qq1697) :); (qq1 qq1698 :) :); have qq1802 := (fun
                   (qq1513 : ¬Tropic.Good qq16 false false qq1489) => have qq1538 := (Tropic.Step.of_zero _ _ true (@Tropic.Step.prod_left qq16 qq198 qq198 _ qq1531 (@Tropic.Op.minComp qq16 qqi5 qq3 qq1513)) :);
                   have qq1542 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ qq26 _ _ _ qq1537 qq1538) qq1541 :); have qq1543 := (Tropic.Step.of_zero _ _ true (@Tropic.Step.prod_left qq16 qq198 qq520 _ qq633
                   (@Tropic.Op.minComp qq16 qqi5 qq3 qq1513)) :); have qq1550 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ qq26 _ _ _ qq632 qq1543) qq1549 :); have qq1572 := (Tropic.X.D.plus _ _ _ _ _ _ qq1542
                   (Tropic.X.D.plus _ _ _ _ _ _ qq1550 qq683 qq1561) qq1571 :); have qq1700 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp qq16 qqi5 qq3 qq1513) :); have qq1701 := (Tropic.X.D.good qq16 true qq5 true qq198
                   (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (@Cash.Proof.leaf (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) (⟨1, 0, 0⟩) qq175) qq568) qq202 qq1700 :); have qq1709 := (Tropic.X.D.plus _ _ _ _ _ _ qq1703
                   (Tropic.X.D.negate _ _ _ _ _ qq1701 qq1702) qq1708 :); have qq1731 := (fun (qq1682 : ¬Tropic.Promo qq16 true qq5 qqi4) => have qq1710 := (Tropic.X.D.lack qq16 qq5 true qqi4 qq1056 (Tropic.X.NF.atom qq16 qqi4) qq1682 :);
                   have qq1721 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ qq1710 qq1077) (Tropic.X.D.plus _ _ _ _ _ _ qq1711 qq1081 qq1716) qq1720 :); have qq1727 := (Tropic.X.D.doneNeg qq16 true qq5 (@Cash.Proof.node
                   (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq569 qq1704) qq1092 (Tropic.X.D.plus _ _ _ _ _ _ qq1709 qq1721 qq1724) qq94 qq1726 :); have qq1728 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction qq1471) qq1727 :);
                   have qq1729 := (Tropic.Step.prod_left qq16 qq5 qq5 qq6 (Tropic.Op.powTwo qq16 qq5) qq1728 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq1696) qq1699 qq1729 :) :); have qq1733 := (fun
                   (qq1681 : ¬Tropic.Good qq16 true false qqi4) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq1731) (Tropic.Step.sign_cover _ _ qq1681) :); have qq1734 := (Tropic.Step.prod_sign _ _ qq573 qq1673 rfl _ false
                   (Classical.byContradiction qq1733) (Tropic.Op.maxX qq16 qq476 qq478) :); have qq1747 := (Tropic.X.D.plus _ _ _ _ _ _ qq1672 (Tropic.X.D.good _ _ qq26 false _ _ qq1680 qq1734) qq1746 :);
                   have qq1780 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ qq809 qq1628 qq1640) (Tropic.X.D.plus _ _ _ _ _ _ qq1657 qq1747 qq1764) qq1779 :); have qq1799 := (Tropic.X.D.plus _ _ _ _ _ _
                   (Tropic.X.D.plus _ _ _ _ _ _ qq1530 qq1572 qq1603) qq1780 qq1798 :); have qq1800 := (Tropic.X.D.doneNeg _ _ _ _ _ qq1799 qq1208 qq1219 :); have qq1801 := (@Iff.mpr _ (Tropic.Good qq16 true true qq26)
                   (Tropic.Op.leSub qq16 qq6 qq14) qq1800 :); (qq1 qq1801 :) :); have qq1804 := (Tropic.Step.prod_left _ _ _ _ (@Eq.refl (NSA.Obj.El qq2) qq1803) (Classical.byContradiction qq1802) :);
                   have qq1808 := (Tropic.X.D.good _ _ qq26 _ _ _ qq1807 (Tropic.Step.of_zero _ _ true qq1804) :); have qq1839 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ qq26 false _ _ qq1511 qq1512)
                   (Tropic.X.D.scale _ _ _ _ _ _ _ _ qq1808 qq1823) qq1838 :); have qq1872 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ qq27 qq1482 qq1488) (Tropic.X.D.plus _ _ _ _ _ _ qq1505 qq1839 qq1856) qq1871 :);
                   have qq1917 := (fun (qq1897 : Tropic.Good qq16 false false qq198) => have qq1898 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good qq16 _ qq26 _ _ _ qq1537 (@Tropic.Step.of_zero qq16 _ _
                   (@Tropic.Step.prod_left qq16 qq198 qq198 _ qq1531 qq1897))) qq1541 :); have qq1899 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good qq16 _ qq26 _ _ _ qq632 (@Tropic.Step.of_zero qq16 _ _
                   (@Tropic.Step.prod_left qq16 qq198 qq520 _ qq633 qq1897))) qq1549 :); have qq1900 := (Tropic.X.D.plus _ _ _ _ _ _ qq1898 (Tropic.X.D.plus _ _ _ _ _ _ qq1899 qq683 qq1561) qq1571 :);
                   have qq1903 := (Tropic.X.D.plus _ _ _ _ _ _ qq1703 (@Tropic.X.D.negate qq16 _ qq5 _ _ (@Tropic.X.D.good qq16 _ qq5 _ qq198 _ qq202 (@Tropic.Step.of_zero qq16 qq198 _ qq1897)) qq1702) qq1708 :); have qq1908 := (fun
                   (qq1902 : ¬Tropic.Promo qq16 true qq5 qqi4) => have qq1904 := (Tropic.X.D.plus _ _ _ _ _ _ qq1903 (@Tropic.X.D.plus qq16 _ qq5 _ _ _ (@Tropic.X.D.negate qq16 _ qq5 qq1056 _ (@Tropic.X.D.lack qq16 qq5 _ qqi4 qq1056
                   (Tropic.X.NF.atom qq16 qqi4) qq1902) qq1077) (Tropic.X.D.plus _ _ _ _ _ _ qq1711 qq1081 qq1716) qq1720) qq1724 :); have qq1905 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction qq1471)
                   (Tropic.X.D.doneNeg _ _ _ _ _ qq1904 qq94 qq1726) :); have qq1906 := (Tropic.Step.prod_left qq16 qq5 qq5 qq6 (Tropic.Op.powTwo qq16 qq5) qq1905 :); (Tropic.Step.cmp_link _ _ _ _
                   (Classical.byContradiction qq1696) qq1699 qq1906 :) :); have qq1910 := (fun (qq1901 : ¬Tropic.Good qq16 true false qqi4) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq1908)
                   (Tropic.Step.sign_cover _ _ qq1901) :); have qq1911 := (Tropic.Step.prod_sign _ _ qq573 qq1673 rfl _ false (Classical.byContradiction qq1910) (Tropic.Op.maxX qq16 qq476 qq478) :);
                   have qq1912 := (Tropic.X.D.plus _ _ _ _ _ _ qq1672 (Tropic.X.D.good _ _ qq26 false _ _ qq1680 qq1911) qq1746 :); have qq1913 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ qq809 qq1628 qq1640)
                   (Tropic.X.D.plus _ _ _ _ _ _ qq1657 qq1912 qq1764) qq1779 :); have qq1914 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ qq1530 qq1900 qq1603) qq1913 qq1798 :);
                   have qq1915 := (Tropic.X.D.doneNeg _ _ _ _ _ qq1914 qq1208 qq1219 :); have qq1916 := (@Iff.mpr _ (Tropic.Good qq16 true true qq26) (Tropic.Op.leSub qq16 qq6 qq14) qq1915 :); (qq1 qq1916 :) :); have qq1922 := (fun
                   (qq1921 : Tropic.Promo qq16 false qq26 qq90) => Tropic.Step.promo_sign _ _ _ _ qq1921 qq1472 :); have qq1925 := (fun (qq1923 : Tropic.Promo qq16 true qq26 qq1803) => Tropic.Step.promo_sign _ _ _ _ qq1923
                   (Tropic.Step.of_zero _ _ true qq1804) :); have qq1929 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ qq1807 qq1925) qq1928 :); have qq1935 := (Tropic.X.D.plus _ _ _ _ _ _
                   (Tropic.X.D.lack _ _ _ _ _ qq95 qq1922) qq1929 qq1934 :); have qq1937 := (Tropic.Step.prod_sign _ _ _ qq291 rfl _ _ (Classical.byContradiction qq1471) qq269 :); have qq1938 := (fun
                   (qq1936 : Tropic.Promo qq16 true qq26 qq291) => Tropic.Step.promo_sign _ _ _ _ qq1936 qq1937 :); have qq1942 := (Tropic.X.D.negate qq16 true qq26 (@Cash.Proof.node (NSA.Obj.El qq2)
                   (Tropic.X.NF.setup qq16) qq86 qq288) qq1941 (Tropic.X.D.lack _ _ _ _ _ qq292 qq1938) qq1940 :); have qq1962 := (fun (qq1919 : ¬Tropic.Promo qq16 true qq26 qq1920) => have qq1949 := (Tropic.X.D.negate _ _ _ _ _
                   (Tropic.X.D.lack _ _ _ _ _ qq1943 qq1919) qq1948 :); have qq1956 := (Tropic.X.D.plus _ _ _ _ _ _ qq1935 (Tropic.X.D.plus _ _ _ _ _ _ qq1949 qq1942 qq1951) qq1955 :); have qq1960 := (Tropic.X.D.doneNeg _ _ _ _ _
                   (Tropic.X.D.plus _ _ _ _ _ _ qq1959 qq1956 qq1957) qq1208 qq1219 :); have qq1961 := (@Iff.mpr _ (Tropic.Good qq16 true true qq26) (Tropic.Op.leSub qq16 qq6 qq14) qq1960 :); (qq1 qq1961 :) :);
                   have qq1963 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq1962) :); have qq1966 := (fun (qq1918 : Tropic.Good qq16 false false qq7) =>
                   have qq1964 := (Tropic.Step.prod_right qq16 qq5 qq7 qq1920 rfl qq1918 :); (Tropic.Step.cmp_link _ qq1684 _ _ qq1963 qq1699 qq1964 :) :); have qq1976 := (fun (qq1896 : ¬Tropic.Good qq16 false false qq89) =>
                   have qq1971 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good qq16 _ qq7 _ _ qq43 (@Tropic.X.NF.sub qq16 qq7 qq104 _ qq43 _ qq43 (@Tropic.Op.subRow qq16 qq7 qq104) (Tropic.X.NF.atom qq16 qq7) (@Eq.refl
                   (NSA.Obj.El qq2) qq104) qq44) (@Tropic.Step.of_zero qq16 _ _ (@Tropic.Op.maxComp qq16 _ qq104 qq1896))) qq1970 :); have qq1973 := (Tropic.X.D.doneNeg _ _ _ _ _ qq1971 (Tropic.X.NF.atom qq16 qq7) qq1972 :);
                   have qq1974 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ (Tropic.Op.minY qq16 qqi5 qq3) qq1973 :); (Tropic.Step.prod_nz _ _ _ _ rfl qq1917 qq1966 (Tropic.Step.sign_zero _ _ qq1969 qq1974) :) :);
                   have qq1978 := (Tropic.Step.prod_right _ _ _ _ qq1977 (Classical.byContradiction qq1976) :); have qq1979 := (Tropic.X.D.good _ _ qq26 _ _ _ qq1895 (Tropic.Step.of_zero _ _ true qq1978) :);
                   have qq2060 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ qq1979 qq1987) qq2037 qq2059 :); have qq2065 := (Tropic.Step.of_zero _ _ true (@Tropic.Step.prod_left qq16 qq1489 qq10 _ qq2061
                   (Classical.byContradiction qq1802)) :); have qq2067 := (Tropic.X.D.negate qq16 true qq26 (@Cash.Proof.node (NSA.Obj.El qq2) (Tropic.X.NF.setup qq16) qq123 qq406) (@Cash.Proof.node (NSA.Obj.El qq2)
                   (Tropic.X.NF.setup qq16) qq149 qq385) (Tropic.X.D.good _ _ qq26 _ _ _ qq2064 qq2065) qq2066 :); have qq2068 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good qq16 _ qq26 _ qq291 _ qq292 qq1937) qq1940 :);
                   have qq2081 := (Tropic.Step.of_zero _ _ true (@Tropic.Step.prod_right qq16 qq454 qq1489 _ qq2072 (Classical.byContradiction qq1802)) :); have qq2085 := (Tropic.X.D.negate _ _ _ _ _
                   (Tropic.X.D.good _ _ qq26 _ _ _ qq2080 qq2081) qq2084 :); have qq2125 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ qq2068 qq2067 qq2071) (Tropic.X.D.plus _ _ _ _ _ _ qq2085 qq2097 qq2103) qq2124 :);
                   have qq2169 := (Tropic.X.D.plus _ _ _ _ _ _ qq1872 (Tropic.X.D.plus _ _ _ _ _ _ qq2060 qq2125 qq2152) qq2168 :); have qq2170 := (Tropic.X.D.doneNeg _ _ _ _ _ qq2169 qq1208 qq1219 :); have qq2171 := (@Iff.mpr _
                   (Tropic.Good qq16 true true qq26) (Tropic.Op.leSub qq16 qq6 qq14) qq2170 :); (qq1 qq2171 :)
                 exact Classical.byContradiction qq2172)) _ _ _ _ _ g m

set_option maxHeartbeats 4000000 in
/-- Price jog, rounding, clipping. -/
theorem horn_near (r) : z.cast r ≈ᵣ[nGoal G] cool.on (z.horn r plus) := by
  have t : smoke (z.X r) fade ≺ₐ[nGoal G] 1 :=
    z.soot _ (i:=506000000) (by decide) (by decide) (by (set_option backward.isDefEq.respectTransparency false in
                                                         let q2 : (Hy ℝ) := hnatCast (HFinset.card (ink r))
                                                         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                         let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                         let q6 := Q 506000000
                                                         have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _))
                                                           (Tropic.Step.of_zero q5 q6 true q3)
                                                         let q9 := Scale.v (QS 506000000)
                                                         let q10 := Tropic.Step.one q5
                                                         have q11 := Tropic.Step.cmp_link q5 q9 q6 q10 (@And.right _ _ (@QS_cmp _)) q8
                                                         have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                         let q14 : (Hy ℝ) := 2 * hnatCast N
                                                         have q15 := Tropic.Op.scaleMul q5 2 (hnatCast N) q14 1 2 rfl (Tropic.Op.castRow q5 2)
                                                         let q16 := Tropic.Op.sub q5 (hnatCast (HFinset.card r)) q14
                                                         let q17 : (Tropic.Basis q5) := { base := 23, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => q6) fun h =>
                                                                                            Tropic.Op.sub q5 q2 (hnatCast (HFinset.card r)))) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => hnatCast (HFinset.card r)) fun h => q14)
                                                           (Tropic.fork q5 6 (fun h => hnatCast N) (Tropic.fork q5 7 (fun h => q16) fun h => Tropic.Op.sub q5 (hnatCast N) q6))) }
                                                         have q18 := Tropic.spot_intro q5 q17 6 (hnatCast N) 23 rfl rfl
                                                         have q19 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q17 5 q14 23 rfl rfl) _ _ q18 _ _ q15
                                                         have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 4 _ 23 rfl rfl) q2 _
                                                           (@Tropic.spot_intro q5 _ 1 q2 23 rfl rfl) (@Tropic.Op.subRow q5 q2 _)) _ (Tropic.Lin.rzNeg _ _ _ q19)
                                                         have q21 := Tropic.spot_intro q5 q17 4 (hnatCast (HFinset.card r)) 23 rfl rfl
                                                         have q22 := Tropic.Op.subRow q5 (hnatCast (HFinset.card r)) q14
                                                         have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q17 7 q16 23 rfl rfl) _ _ (Tropic.spot_intro q5 q17 5 q14 23 rfl rfl) _ _ q21 q22
                                                         have q24 := Tropic.Lin.rzPlus _ _ _ q23 _ (@Tropic.Lin.rzTimes q5 q17 _ (@Tropic.Lin.radd q5 q17 _ _ (@Tropic.spot_intro q5 q17 8 _ 23 rfl rfl) q6 _
                                                           (@Tropic.spot_intro q5 q17 2 q6 23 rfl rfl) _ _ q18 (@Tropic.Op.subRow q5 _ q6)) 2)
                                                         have q25 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q24)
                                                         have q29 := Tropic.spot_intro q5 q17 3 (Tropic.Op.sub q5 q2 (hnatCast (HFinset.card r))) 23 rfl rfl
                                                         have q30 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) (@ink_card r))
                                                         have q31 := Tropic.Op.leSub q5 (hnatCast (HFinset.card r)) q14
                                                         have q32 := @Iff.mp _ (Tropic.Good q5 true true q16) q31 (reads_bound r)
                                                         have q33 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q17 7 q16 23 rfl rfl) q32
                                                         have q34 := Tropic.spot_intro q5 q17 8 (Tropic.Op.sub q5 (hnatCast N) q6) 23 rfl rfl
                                                         have q35 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q6) (@QN_cast _))
                                                         have q36 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q34 q35) 2
                                                         have q37 := Tropic.Lin.plus q5 q17 true q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q33 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) 2) q36
                                                         have q38 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q29 q30) _ q37
                                                         have q46 := Tropic.checked q5 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 23 1)))))) 23 rfl rfl
                                                         have q48 := fun (q1 : ¬Scale.Mod (QS 506000000) q2) => have q41 := (fun (q39 : Tropic.Good q5 true true q2) => have q40 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (HFinset.card
                                                           (ink r))) q39 :); (Tropic.Step.cmp_z q5 q9 q2 q10 q1 q40 :) :); have q43 := (fun (q12 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 q6) =>
                                                           have q26 := (Tropic.Lin.ofSmall q5 q17 true q2 true q6 (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q5 q17 2 q6 23 rfl rfl) q12 :);
                                                           have q27 := (Tropic.Lin.times q5 q17 true q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) q26 2 :); have q28 := (Tropic.Lin.plus q5 q17 true q2 (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))
                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 6)) 2)))))
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))
                                                           (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 23 6)))) 2))) q25 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) 2) q27 :); (Tropic.Lin.finish q5 q17 true q2 true (Tropic.Pack.spot
                                                           (Nat.pow 23 1)) (@Tropic.spot_intro q5 _ 1 q2 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                           (Tropic.Pack.spot (Nat.pow 23 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 6)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) 2))) (Tropic.Pack.times (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 23 2))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))
                                                           (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q38) 0 (@Tropic.checked q5 q17 _ 23 rfl rfl) q41 :) :);
                                                           have q44 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 1 q2 23 rfl rfl) _ _ (Tropic.spot_intro q5 q17 2 q6 23 rfl rfl) (Classical.byContradiction q43)
                                                           (Tropic.Step.cmp_z q5 q9 q2 q10 q1) (Tropic.Mag.twoMark q5 q9) :); have q45 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ q9 q9 q6 _
                                                           (@Tropic.spot_intro q5 _ 2 q6 23 rfl rfl) q10 _ (@Tropic.spot_intro q5 _ 0 q10 23 rfl rfl) (@And.right _ _ (@QS_cmp _)) q8 (@Tropic.Mag.rootMark q5 q9)) _ q44 :);
                                                           have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 0 q10 23 rfl rfl) _ _ (Tropic.spot_intro q5 q17 1 q2 23 rfl rfl) q1 q11 _ q45 q46 :);
                                                           (Tropic.Mag.finish _ _ q47 :)
                                                         exact Classical.byContradiction q48))
  have h : (z.cast r).d2 (cool.on (z.horn r plus)) ≤
      smoke (z.cast r) fade + (G.res' K⁻¹ (by (set_option backward.isDefEq.respectTransparency false in
                                               rename_i qi1 _ _ _
                                               have q2 := @Nat.le_of_ble_eq_true (Nat.succ 507000000) 510000000 rfl
                                               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                               let q5 := Q 507000000
                                               have q6 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Q 510000000) (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap q2)
                                               have q7 := Tropic.Step.cmp_link q4 (Scale.v G) (Q 510000000) (Tropic.Step.one q4) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q6)
                                               have q8 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => K⁻¹) fun h => q5) }) 0 (Tropic.Step.one q4) 9 rfl rfl
                                               have q9 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.ofOne _ _ _ q8)
                                               have q14 := fun (q10 : Tropic.Good q4 false false q5) => have q11 := (Iff.mpr (Tropic.Step.inv_good q4 q5 (K⁻¹) rfl false false) q10 :); have q12 := (Iff.mp (Tropic.Step.inv_good q4 q5
                                                 (K⁻¹) rfl true true) (Tropic.Step.of_zero q4 (K⁻¹) true q11) :); (@Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _
                                                                                                                     (@Q_large _)) q12 :)
                                               have q15 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => K⁻¹) fun h => q5) }) 2 q5 9 rfl rfl
                                               have q16 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => K⁻¹) fun h => q5) }) 1 (K⁻¹) 9 rfl rfl
                                               have q17 := Tropic.Mag.ofInv _ _ _ _ q15 _ _ q16 (@Eq.refl (NSA.Obj.El (fixed ℝ)) (K⁻¹)) q14
                                               have q18 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q17)
                                               have q19 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ q8 _ _ q15 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q7
                                               have q20 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q9 2) _ (Tropic.Mag.plus _ _ _ _ q18 _ q19)
                                               have q21 := Tropic.checked q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => K⁻¹) fun h => q5) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 0)) 2) (Tropic.Pack.plus
                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 9 0))))))) 9 rfl rfl
                                               have q23 := fun (q1 : ¬Scale.Mod G K⁻¹) => have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ q16 q1 q7 _ q20 q21 :); (Tropic.Mag.finish _ _ q22 :)
                                               exact Classical.byContradiction q23)))^2 := by
    unfold smoke horn tune
    (suffices q0 : ∀ (w : NSA.Obj.El (Samples T)), Flag.d (Sector.see (piece z w) ((X z r).val (ifst w))) (Flag.rescore (Flag.rescore (Sector.see (piece z w) ((X z r).val (ifst w)) + Obj.const (Sector.obj (piece z w)) (offset G plus
       (level w) (notch w)) (offset_m plus (level w) (notch w))) (Notch.dial G plus).run (Notch.dial G plus).mono (Notch.dial G plus).mod (Notch.dial G plus).legal) (curve cool G).run (curve cool G).mono (curve cool G).mod
       (curve cool G).legal) ^ 2 ≤ Flag.excess (Sector.see (piece z w) ((X z r).val (ifst w))) 0 (Scale.res G fade) + Scale.res' G K⁻¹ (Classical.byContradiction fun h => (fun h h_1 h_2 h_3 =>
       Tropic.Mag.finish { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v G)
       (Tropic.Mag.forceOut { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 9, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                     (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
       (fun h => K⁻¹) fun h => Q 507000000) } (Scale.v G) (Scale.v G) (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.Pack.spot (Nat.pow 9 0))
       (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 9, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                   (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                   (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
       (fun h => K⁻¹) fun h => Q 507000000) } 0 (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) 9 (Eq.refl
       (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })) (Eq.refl 9)) K⁻¹ (Tropic.Pack.spot (Nat.pow 9 1))
       (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 9, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                   (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                   (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
       (fun h => K⁻¹) fun h => Q 507000000) } 1 K⁻¹ 9 (Eq.refl K⁻¹) (Eq.refl 9)) h h_1 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 0)) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))))
       (Tropic.Mag.plus { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 9, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                 (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
       (fun h => K⁻¹) fun h => Q 507000000) } (Scale.v G) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 0)) 2)
       (Tropic.Mag.times { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 9, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                  (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                  (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
       (fun h => K⁻¹) fun h => Q 507000000) } (Scale.v G) (Tropic.Pack.spot (Nat.pow 9 0))
       (Tropic.Mag.ofUnit { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 9, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                   (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                   (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
       (fun h => K⁻¹) fun h => Q 507000000) } (Scale.v G) (Tropic.Pack.spot (Nat.pow 9 0))
       (Tropic.Mag.ofOne { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 9, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                  (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                  (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
       (fun h => K⁻¹) fun h => Q 507000000) } (Tropic.Pack.spot (Nat.pow 9 0))
       (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 9, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                   (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                   (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
       (fun h => K⁻¹) fun h => Q 507000000) } 0 (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) 9 (Eq.refl
       (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })) (Eq.refl 9)))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))))
       (Tropic.Mag.plus { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 9, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                 (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
       (fun h => K⁻¹) fun h => Q 507000000) } (Scale.v G) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 1))))
       (Tropic.Mag.ofUnit { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 9, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                   (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                   (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
       (fun h => K⁻¹) fun h => Q 507000000) } (Scale.v G) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 1))))
       (Tropic.Mag.negUnit { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 9, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                    (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                    (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
       (fun h => K⁻¹) fun h => Q 507000000) } (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 1)))
       (Tropic.Mag.ofInv { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 9, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                  (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                  (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
       (fun h => K⁻¹) fun h => Q 507000000) } (Q 507000000) (Tropic.Pack.spot (Nat.pow 9 2))
       (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 9, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                   (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                   (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
       (fun h => K⁻¹) fun h => Q 507000000) } 2 (Q 507000000) 9 (Eq.refl (Q 507000000)) (Eq.refl 9)) K⁻¹ (Tropic.Pack.spot (Nat.pow 9 1))
       (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 9, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                   (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                   (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
       (fun h => K⁻¹) fun h => Q 507000000) } 1 K⁻¹ 9 (Eq.refl K⁻¹) (Eq.refl 9)) (Eq.refl K⁻¹) h_2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))
       (Tropic.Mag.strong { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 9, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                   (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                   (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
       (fun h => K⁻¹) fun h => Q 507000000) } (Scale.v G) (Tropic.Step.two { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
       (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.Pack.spot (Nat.pow 9 0))
       (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 9, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                   (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                   (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
       (fun h => K⁻¹) fun h => Q 507000000) } 0 (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) 9 (Eq.refl
       (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })) (Eq.refl 9)) (Q 507000000) (Tropic.Pack.spot (Nat.pow 9 2))
       (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 9, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                   (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                   (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
       (fun h => K⁻¹) fun h => Q 507000000) } 2 (Q 507000000) 9 (Eq.refl (Q 507000000)) (Eq.refl 9)) h_3 h_1)))
       (Tropic.checked { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 9, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
       (fun h => K⁻¹) fun h => Q 507000000) } (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 0)) 2)
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))))) 9
       (Eq.refl 9) (Eq.refl true)))) h (Tropic.Step.cmp_link { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v G) (Q 510000000)
       (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) tall
       (Tropic.Step.cmp_z { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 507000000) (Q 510000000)
       (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) ((Iff.refl ¬Grow (Q 507000000) (Q 510000000) 1).mp (Q_gap (Nat.le_of_ble_eq_true
       (Eq.refl true)))))) ((fun h h_1 => h ((Tropic.Step.inv_good { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 507000000) K⁻¹ (Eq.refl K⁻¹) false false).mpr h_1))
       ((fun h h_1 => h (Tropic.Step.of_zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } K⁻¹ true h_1)) ((fun h h_1 => h
       ((Tropic.Step.inv_good { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 507000000) K⁻¹ (Eq.refl K⁻¹) true true).mp h_1))
       ((Tropic.Op.ltNot { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
       (Q 507000000)).mp (Q_large 507000000).left)))) ((Iff.refl ¬Grow 2 (Q 507000000) 1).mp (Q_large 507000000).right)) ^ 2 * dim (Sector.obj (piece z w)) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 qi3 qi4
        have q1 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
        have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q1
        have q3 := @instHFiniteProdObj _ _ qi2 q2
        have q4 := @testable_prod _ _ instTestableLevel instTestableJog
        have q5 := @testable_prod _ _ qi3 (@testable_prod _ _ instTestableThrow q4)
        have q6 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
        have q7 := @instNonemptyElProdObj _ _ instNonemptyElThrow q6
        have q8 := @instNonemptyElProdObj _ _ qi4 q7
        have q9 := @smoke._proof_1 G κ C (Tray.lab (tray z)) (cast z r) fade
        have q11 := @Nat.le_of_ble_eq_true (Nat.succ 507000000) 510000000 rfl
        have q12 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
        let q13 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q12 }
        let q14 := Q 507000000
        have q15 := @Iff.mp _ (¬Tropic.Cmp q13 q14 (Q 510000000) (Tropic.Step.one q13)) (@Iff.refl _) (Q_gap q11)
        have q16 := Tropic.Step.cmp_link q13 (Scale.v G) (Q 510000000) (Tropic.Step.one q13) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q15)
        have q17 := Tropic.spot_intro q13 ({ base := 9, env := Tropic.fork q13 0 (fun h => Tropic.Step.one q13) (Tropic.fork q13 1 (fun h => K⁻¹) fun h => q14) }) 0 (Tropic.Step.one q13) 9 rfl rfl
        have q18 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.ofOne _ _ _ q17)
        have q20 := Tropic.Step.inv_good q13 q14 (K⁻¹) rfl false false
        have q24 := fun (q19 : Tropic.Good q13 false false q14) => have q21 := (Tropic.Step.of_zero q13 (K⁻¹) true (Iff.mpr q20 q19) :); have q22 := (Iff.mp (Tropic.Step.inv_good q13 q14 (K⁻¹) rfl true true) q21 :);
          (@Iff.mp (0 < q14) (¬Tropic.Good q13 true true q14) (Tropic.Op.ltNot q13 (Tropic.Step.zero q13) q14) (@And.left _ _ (@Q_large _)) q22 :)
        have q25 := Tropic.spot_intro q13 ({ base := 9, env := Tropic.fork q13 0 (fun h => Tropic.Step.one q13) (Tropic.fork q13 1 (fun h => K⁻¹) fun h => q14) }) 2 q14 9 rfl rfl
        have q26 := Tropic.spot_intro q13 ({ base := 9, env := Tropic.fork q13 0 (fun h => Tropic.Step.one q13) (Tropic.fork q13 1 (fun h => K⁻¹) fun h => q14) }) 1 (K⁻¹) 9 rfl rfl
        have q27 := Tropic.Mag.ofInv _ _ _ _ q25 _ _ q26 (@Eq.refl (NSA.Obj.El (fixed ℝ)) (K⁻¹)) q24
        have q28 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q27)
        have q29 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ q17 _ _ q25 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q16
        have q30 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q18 2) _ (Tropic.Mag.plus _ _ _ _ q28 _ q29)
        have q31 := Tropic.checked q13 ({ base := 9, env := Tropic.fork q13 0 (fun h => Tropic.Step.one q13) (Tropic.fork q13 1 (fun h => K⁻¹) fun h => q14) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 0)) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot
          (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))))) 9 rfl rfl
        have q33 := fun (q10 : ¬Scale.Mod G K⁻¹) => have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ q26 q10 q16 _ q30 q31 :); (Tropic.Mag.finish _ _ q32 :)
        have q34 := Classical.byContradiction q33
        have q35 := @stat_const G κ C (Tray.lab (tray z)) (Scale.res' G K⁻¹ q34 ^ 2)
        have q36 := @tune._proof_1 _ qi2
        have q37 := @tune._proof_2 _ qi3
        have q38 := @tune._proof_3 _ qi4
        have q39 := @id (∀ (w : NSA.Obj.El (Tray.lab (tray z)).Ω), Flag.d ((cast z r).val w) ((on cool (Ray.bend (bounce z (X z r) + stepRay z plus) (Notch.dial G plus))).val w) ^ 2 ≤ Flag.excess ((cast z r).val w) 0
          (Scale.res G fade) + Scale.res' G K⁻¹ q34 ^ 2 * dim ((Tray.lab (tray z)).V w)) q0
        exact Stat.le (@Ray.stat_d2 G κ C _ _ _) (Stat.add (eval_stat q9) q35) q39)); intro w
    rw [show G.res fade = G.res' fade (by (set_option backward.isDefEq.respectTransparency false in
                                           rename_i qi1 _ _ _
                                           have q2 := @Nat.le_of_ble_eq_true (Nat.succ 506000002) 510000000 rfl
                                           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                           let q5 := Q 506000002
                                           have q6 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Q 510000000) (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap q2)
                                           have q7 := Tropic.Step.cmp_link q4 (Scale.v G) (Q 510000000) (Tropic.Step.one q4) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q6)
                                           have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => q5) fun h =>
                                             Tropic.Step.cost q4 q5) }) 0 (Tropic.Step.one q4) 7 rfl rfl
                                           have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => q5) fun h =>
                                             Tropic.Step.cost q4 q5) }) 1 (Q 510000000) 7 rfl rfl
                                           have q10 := Tropic.Mag.weak _ _ _ _ _ _ q9 _ _ q8 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q6) (@Tropic.Mag.rightMark q4 _ q5 _ (@Tropic.Mag.rootMark q4 _))
                                           have q11 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => q5) fun h =>
                                             Tropic.Step.cost q4 q5) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                                           have q12 := Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ q9 q6 q7 _ q10 q11
                                           have q15 := fun (q13 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _))
                                             (Tropic.Step.of_zero q4 q5 true q13)
                                           have q16 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => q5) fun h =>
                                             Tropic.Step.cost q4 q5) }) 2 q5 7 rfl rfl
                                           have q17 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => q5) fun h =>
                                             Tropic.Step.cost q4 q5) }) 3 (Tropic.Step.cost q4 q5) 7 rfl rfl
                                           have q18 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 q5 (Scale.v G))
                                           have q19 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _ q16 _ _ q17 (Tropic.Step.cost_lb q4 q5) q15 q18
                                           have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ q5 _ (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) (@Tropic.Mag.leftMark q4 _ q5 _ (@Tropic.Mag.rootMark q4 _))) _ q19
                                           have q21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q8)) _ q20
                                           have q24 := fun (q1 : ¬Scale.Mod G fade) => have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ (@Tropic.spot_intro q4 _ 2 q5 7 rfl rfl) q1 q7 _ q21 (@Tropic.checked q4 _ _ 7 rfl rfl) :);
                                             (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q12 q22) :)
                                           exact Classical.byContradiction q24)) from rfl]
    unfold Flag.excess
    let L := (z.piece w).see (z.X r (ifst w))
    (suffices q0 : ∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → @LE.le (NSA.Obj.El (fixed ℝ)) _ (@HPow.hPow (NSA.Obj.El (fixed ℝ)) ℕ (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El
       (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ x (@Curve.run G (curve cool G) (@Curve.run G (Notch.dial G plus) (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ x (offset G plus (level w)
       (notch w)))))) 2) (max (x + -fade - 0) 0 ^ 2 + max (0 + -fade - x) 0 ^ 2 + K⁻¹ ^ 2 * 1) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 qi3 qi4
        let q1 := Sector.obj (piece z w)
        have q2 := @Stage.Eval.const _ κ C q1 L L (stageOf L L) _ (@offset_m _ qi1 plus (level w) (notch w))
        have q3 := Stage.Eval.add (@Stage.Eval.x G κ C q1 L L (stageOf L L)) q2
        have q4 := Stage.Eval.rescore q3 _ (@Curve.mono G (Notch.dial G plus)) (@Curve.mod G (Notch.dial G plus)) (@Curve.legal G (Notch.dial G plus))
        have q5 := Stage.Eval.rescore q4 _ (@Curve.mono G (curve cool G)) (@Curve.mod G (curve cool G)) (@Curve.legal G (curve cool G))
        have q6 := Stage.Eval.d (@Stage.Eval.x G κ C q1 L L (stageOf L L)) q5
        have q8 := @Nat.le_of_ble_eq_true (Nat.succ 506000002) 510000000 rfl
        have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
        let q10 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q9 }
        let q11 := Q 506000002
        let q12 := Q 510000000
        let q13 := Tropic.Step.one q10
        have q14 := @Iff.mp _ (¬Tropic.Cmp q10 q11 q12 q13) (@Iff.refl _) (Q_gap q8)
        have q15 := Tropic.Step.cmp_link q10 (Scale.v G) q12 q13 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q14)
        let q16 : (Tropic.Basis q10) := { base := 7, env := Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q13) fun h => q12) (Tropic.fork q10 2 (fun h => q11) fun h => Tropic.Step.cost q10 q11) }
        have q17 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q16 1 q12 7 rfl rfl) _ _ (Tropic.spot_intro q10 q16 0 q13 7 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q14) (@Tropic.Mag.rightMark q10 _ q11 _
          (@Tropic.Mag.rootMark q10 _))
        have q18 := Tropic.checked q10 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
        have q19 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q16 0 q13 7 rfl rfl) _ _ (Tropic.spot_intro q10 q16 1 q12 7 rfl rfl) q14 q15 _ q17 q18
        let q21 := Tropic.Step.zero q10
        have q23 := fun (q20 : Tropic.Good q10 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q10 true true q11) (Tropic.Op.ltNot q10 q21 q11) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q10 q11 true q20)
        have q24 := Tropic.spot_intro q10 q16 3 (Tropic.Step.cost q10 q11) 7 rfl rfl
        have q25 := Tropic.Mag.twoMark q10 (Tropic.Mag.join q10 q11 (Scale.v G))
        have q26 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q10) _ _ (Tropic.spot_intro q10 q16 2 q11 7 rfl rfl) _ _ q24 (Tropic.Step.cost_lb q10 q11) q23 q25
        have q27 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q10 q16 _ q11 _ (@Tropic.spot_intro q10 q16 3 _ 7 rfl rfl) (@Tropic.Mag.leftMark q10 _ q11 _ (@Tropic.Mag.rootMark q10 _))) _ q26
        have q28 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q16 _ _ (@Tropic.Mag.ofOne q10 q16 _ (Tropic.spot_intro q10 q16 0 q13 7 rfl rfl))) _ q27
        have q31 := fun (q7 : ¬Scale.Mod G fade) => have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q16 0 q13 7 rfl rfl) _ _ (Tropic.spot_intro q10 q16 2 q11 7 rfl rfl) q7 q15 _ q28
          (@Tropic.checked q10 q16 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q19 q29) :)
        have q32 := Stage.scalar_rep _ (Classical.byContradiction q31)
        have q33 := Stage.Eval.tail (@Stage.Eval.x G κ C q1 L L (stageOf L L)) (@Stage.Eval.zero G κ C q1 L L (stageOf L L)) (Stage.Scalar.neg q32)
        have q34 := Stage.Val.add q33 (@Stage.Eval.tail G κ C q1 L L _ _ _ _ _ (@Stage.Eval.zero G κ C q1 L L (stageOf L L)) (@Stage.Eval.x G κ C q1 L L (stageOf L L)) _ _ (Stage.Scalar.neg q32))
        have q36 := @Nat.le_of_ble_eq_true (Nat.succ 507000000) 510000000 rfl
        let q37 := Q 507000000
        have q38 := @Iff.mp _ (¬Tropic.Cmp q10 q37 q12 q13) (@Iff.refl _) (Q_gap q36)
        have q39 := Tropic.Step.cmp_link q10 (Scale.v G) q12 q13 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q38)
        let q40 : (Tropic.Basis q10) := { base := 9, env := Tropic.fork q10 0 (fun h => q13) (Tropic.fork q10 1 (fun h => K⁻¹) fun h => q37) }
        have q41 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q10 q40 0 q13 9 rfl rfl)
        have q42 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q41) 2
        have q44 := Tropic.Step.inv_good q10 q37 (K⁻¹) rfl false false
        have q48 := fun (q43 : Tropic.Good q10 false false q37) => have q45 := (Tropic.Step.of_zero q10 (K⁻¹) true (Iff.mpr q44 q43) :); have q46 := (Iff.mp (Tropic.Step.inv_good q10 q37 (K⁻¹) rfl true true) q45 :);
          (@Iff.mp (0 < q37) (¬Tropic.Good q10 true true q37) (Tropic.Op.ltNot q10 q21 q37) (@And.left _ _ (@Q_large _)) q46 :)
        have q49 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q10 q40 2 q37 9 rfl rfl) _ _ (Tropic.spot_intro q10 q40 1 (K⁻¹) 9 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) (K⁻¹)) q48
        have q50 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q49)
        have q51 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q10 q40 0 q13 9 rfl rfl) _ _ (Tropic.spot_intro q10 q40 2 q37 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q39
        have q52 := Tropic.Mag.plus _ _ _ _ q42 _ (Tropic.Mag.plus _ _ _ _ q50 _ q51)
        have q53 := Tropic.checked q10 q40 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 0)) 2)
          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 9 0))))))) 9 rfl rfl
        have q55 := fun (q35 : ¬Scale.Mod G K⁻¹) => have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q40 0 q13 9 rfl rfl) _ _ (Tropic.spot_intro q10 q40 1 (K⁻¹) 9 rfl rfl) q35 q39 _ q52 q53 :);
          (Tropic.Mag.finish _ _ q54 :)
        have q56 := Stage.scalar_rep _ (Classical.byContradiction q55)
        have q57 := Stage.Val.mul_l (@Stage.dim G κ C q1 L L (stageOf L L)) (Stage.Scalar.pow q56 2)
        exact Stage.finish _ (Stage.le q6 (Stage.Val.add q34 q57)) q0))
    intro x; intros
    simp only [Notch.dial,Notch.pose,offset,if_true,sub_zero,zero_add,mul_one]
    rw [← sub_eq_add_neg x fade]
    exact shadow x (notch w)
  have g : smoke (z.cast r) fade ≤ smoke (z.X r) fade := z.bounce_smoke _ _
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
   have q3 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q2
   have q4 := @instHFiniteProdObj _ _ qi2 q3
   have q5 := @testable_prod _ _ instTestableLevel instTestableJog
   have q6 := @testable_prod _ _ qi3 (@testable_prod _ _ instTestableThrow q5)
   have q7 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
   have q8 := @instNonemptyElProdObj _ _ instNonemptyElThrow q7
   have q9 := @instNonemptyElProdObj _ _ qi4 q8
   let q10 := on cool (horn z r plus)
   let q11 := Q 506000000
   have q13 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q14 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 }
   let q15 := Tropic.Step.one q14
   have q16 := @Nat.le_of_ble_eq_true (Nat.succ 507000000) 510000000 rfl
   let q17 := Q 507000000
   let q18 := Q 510000000
   have q19 := @Iff.mp _ (¬Tropic.Cmp q14 q17 q18 q15) (@Iff.refl _) (Q_gap q16)
   have q20 := Tropic.Step.cmp_link q14 (Scale.v G) q18 q15 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q19)
   let q21 := Scale.R.val (Scale.res G q11)
   let q22 := q11 - q21
   let q23 := Tropic.Step.cost q14 q21
   let q24 := smoke (cast z r) fade
   let q25 := Scale.R.val q24
   let q26 := K⁻¹
   let q28 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q13 }
   let q29 := Tropic.Step.one q28
   have q30 := @Iff.mp _ (¬Tropic.Cmp q28 q17 q18 q29) (@Iff.refl _) (Q_gap q16)
   have q31 := Tropic.Step.cmp_link q28 (Scale.v G) q18 q29 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q30)
   let q32 : (Tropic.Basis q28) := { base := 9, env := Tropic.fork q28 0 (fun h => q29) (Tropic.fork q28 1 (fun h => q26) fun h => q17) }
   have q33 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q28 q32 0 q29 9 rfl rfl)
   have q34 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q33) 2
   have q39 := fun (q35 : Tropic.Good q28 false false q17) => have q36 := (Iff.mpr (Tropic.Step.inv_good q28 q17 q26 rfl false false) q35 :); have q37 := (Iff.mp (Tropic.Step.inv_good q28 q17 q26 rfl true true)
     (Tropic.Step.of_zero q28 q26 true q36) :); (@Iff.mp (0 < q17) (¬Tropic.Good q28 true true q17) (Tropic.Op.ltNot q28 (Tropic.Step.zero q28) q17) (@And.left _ _ (@Q_large _)) q37 :)
   have q40 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q28 q32 2 q17 9 rfl rfl) _ _ (Tropic.spot_intro q28 q32 1 q26 9 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q26) q39
   have q41 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q40)
   have q42 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q28 q32 0 q29 9 rfl rfl) _ _ (Tropic.spot_intro q28 q32 2 q17 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q31
   have q43 := Tropic.Mag.plus _ _ _ _ q34 _ (Tropic.Mag.plus _ _ _ _ q41 _ q42)
   have q44 := Tropic.checked q28 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 0)) 2)
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9 0))))))) 9 rfl rfl
   have q46 := fun (q27 : ¬Scale.Mod G q26) => have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q28 q32 0 q29 9 rfl rfl) _ _ (Tropic.spot_intro q28 q32 1 q26 9 rfl rfl) q27 q31 _ q43 q44 :); (Tropic.Mag.finish _ _ q45 :)
   have q47 := Classical.byContradiction q46
   let q48 := Scale.res' G q26 q47
   let q49 := q48 ^ 2
   let q50 := Ray.d2 (cast z r) q10
   let q51 := Scale.R.val q50
   let q52 := Tropic.Op.sub q14 q51 (q25 + Scale.R.val q49)
   let q53 := Scale.R.val (smoke (X z r) fade)
   let q54 := Tropic.Op.sub q14 q25 q53
   let q55 := Scale.R.val (Scale.res G q26)
   let q56 : (Tropic.Basis q14) := { base := 23, env := Tropic.fork q14 8 (Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q22) fun h => q15) (Tropic.fork q14 2 (fun h => q11) fun h => q18)) (Tropic.fork q14 5
                                       (Tropic.fork q14 4 (fun h => Tropic.Step.cost q14 q11) fun h => q17) (Tropic.fork q14 6 (fun h => Tropic.Step.cost q14 q17) (Tropic.fork q14 7 (fun h => q21) fun h => q23)))) (Tropic.fork q14 13
     (Tropic.fork q14 10 (Tropic.fork q14 9 (fun h => q25) fun h => Scale.R.val q48 ^ 2) (Tropic.fork q14 11 (fun h => q25 + Scale.R.val q49) (Tropic.fork q14 12 (fun h => q52) fun h => q51))) (Tropic.fork q14 15 (Tropic.fork q14 14
     (fun h => q54) fun h => q53) (Tropic.fork q14 16 (fun h => q26 - q55) (Tropic.fork q14 17 (fun h => q55) fun h => q26)))) }
   let q57 := Tropic.Mag.join q14 (Tropic.Mag.join q14 q17 (Scale.v G)) q11
   have q58 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q14 q57)
   have q59 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q56 3 q18 23 rfl rfl) _ _ (Tropic.spot_intro q14 q56 1 q15 23 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q19) (Tropic.Mag.rightMark _ _ _ _ q58)
   have q60 := Tropic.checked q14 q56 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 3))))) 23 rfl rfl
   have q61 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q56 1 q15 23 rfl rfl) _ _ (Tropic.spot_intro q14 q56 3 q18 23 rfl rfl) q19 q20 _ q59 q60
   have q62 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q14 q56 1 q15 23 rfl rfl)
   have q63 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q14 q56 4 _ 23 rfl rfl) (@Tropic.Mag.rightMark q14 q57 _ q11 (Tropic.Mag.rootMark q14 q57))
   have q66 := fun (q64 : Tropic.Good q14 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q14 true true q11) (Tropic.Op.ltNot q14 (Tropic.Step.zero q14) q11) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q14 q11 true q64)
   have q67 := Tropic.spot_intro q14 q56 4 (Tropic.Step.cost q14 q11) 23 rfl rfl
   let q68 := Tropic.Step.two q14
   have q69 := Tropic.Mag.weak _ _ _ q68 _ _ (Tropic.spot_intro q14 q56 2 q11 23 rfl rfl) _ _ q67 (Tropic.Step.cost_lb q14 q11) q66 (Tropic.Mag.twoMark q14 q57)
   have q70 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q57 _ q62) _ (Tropic.Mag.plus _ _ _ _ q63 _ q69)
   have q72 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q14 q56 6 _ 23 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q58)
   have q73 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 507000000 rfl
   have q74 := @Iff.mp _ (¬Tropic.Cmp q14 q11 q17 q15) (@Iff.refl _) (Q_gap q73)
   have q75 := Tropic.Mag.weak _ _ _ q68 _ _ (Tropic.spot_intro q14 q56 5 q17 23 rfl rfl) _ _ (@Tropic.spot_intro q14 q56 6 _ 23 rfl rfl) (Tropic.Step.cost_lb q14 q17) (Tropic.Step.cmp_z _ _ _ _ q74) (Tropic.Mag.twoMark q14 q57)
   have q76 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q57 _ q62) _ (Tropic.Mag.plus _ _ _ _ q72 _ q75)
   have q77 := Tropic.checked q14 q56 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))))) 23 rfl rfl
   have q78 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q56 1 q15 23 rfl rfl) _ _ (Tropic.spot_intro q14 q56 5 q17 23 rfl rfl) q74 q20 _ q76 q77
   have q80 := fun (q12 : ¬Tropic.Cmp q14 (Scale.v G) q11 q15) => have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q56 1 q15 23 rfl rfl) _ _ (Tropic.spot_intro q14 q56 2 q11 23 rfl rfl) q12 q20 _ q70
     (@Tropic.checked q14 q56 _ 23 rfl rfl) :); have q79 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q61 q71) q78 :); (Tropic.Mag.finish _ _ q79 :)
   have q81 := Tropic.Op.impApp _ _ (@Scale.res_approx G q11) (Classical.byContradiction q80)
   have q82 := @Iff.mp _ (¬Tropic.Cmp q14 (Scale.v G) q15 q22) (@Iff.refl _) q81
   have q86 := Tropic.Lin.ofZero _ _ true q21 _ (@Tropic.Lin.rzNeg q14 q56 _ (@Tropic.Lin.radd q14 q56 q22 _ (Tropic.spot_intro q14 q56 0 q22 23 rfl rfl) q21 _ (Tropic.spot_intro q14 q56 7 q21 23 rfl rfl) q11 _
     (Tropic.spot_intro q14 q56 2 q11 23 rfl rfl) (@Tropic.Op.subRow q14 q11 q21)))
   have q88 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q11 _ q62) 3
   have q93 := Tropic.Mag.ofUnit _ _ q68 _ (Tropic.Mag.negUnit _ _ _ q62)
   have q96 := fun (q94 : Tropic.Good q14 false false q23) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q94)
   have q105 := @Iff.mp _ (¬Tropic.Cmp q14 q68 q11 q15) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q106 := Tropic.checked q14 q56 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))))) 23 rfl rfl
   have q110 := Tropic.Mag.marked _ _ _ _ _ q67 (Tropic.Mag.rootMark q14 q11)
   have q116 := Tropic.Lin.ofZero _ _ true q51 _ (@Tropic.Lin.rzPlus q14 q56 _ (@Tropic.Lin.radd q14 q56 q25 _ (@Tropic.spot_intro q14 q56 9 q25 23 rfl rfl) _ _ (@Tropic.spot_intro q14 q56 10 _ 23 rfl rfl) _ _
     (@Tropic.spot_intro q14 q56 11 _ 23 rfl rfl) rfl) _ (@Tropic.Lin.radd q14 q56 q52 _ (@Tropic.spot_intro q14 q56 12 q52 23 rfl rfl) _ _ (@Tropic.spot_intro q14 q56 11 _ 23 rfl rfl) q51 _ (Tropic.spot_intro q14 q56 13 q51 23 rfl rfl)
     (@Tropic.Op.subRow q14 q51 _)))
   have q120 := fun (q118 : Tropic.Cmp q14 q21 q15 q53) => Iff.mp (@Iff.refl _) t (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q118)
   have q123 := @Iff.mp _ (Tropic.Good q14 true true q54) (Tropic.Op.leSub q14 q25 q53) (@Iff.mp _ _ (@RTrop.le G q24 _) g)
   have q124 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q14 q56 14 q54 23 rfl rfl) q123
   have q128 := @smoke_nn G κ C (Tray.lab (tray z)) (cast z r) fade
   have q129 := @Iff.mp _ (Tropic.Good q14 true false q25) (@RTrop.le G 0 q24) q128
   have q142 := @Iff.mp (q51 ≤ Scale.R.val (q24 + q49)) (Tropic.Good q14 true true q52) (@Tropic.Op.leSub q14 q51 _) (@Iff.mp _ _ (@RTrop.le G q50 _) h)
   have q143 := Tropic.Lin.ofGood _ _ _ q51 _ _ _ (Tropic.spot_intro q14 q56 12 q52 23 rfl rfl) q142
   have q147 := @Ray.d2_nonneg G κ C (Tray.lab (tray z)) (cast z r) q10
   have q148 := @Iff.mp _ (Tropic.Good q14 true false q51) (@RTrop.le G 0 q50) q147
   have q158 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q14 q56 5 q17 23 rfl rfl) _ _ (Tropic.spot_intro q14 q56 18 q26 23 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q74)
   have q159 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q158)
   have q160 := Tropic.Mag.strong _ _ q11 _ _ _ (Tropic.spot_intro q14 q56 1 q15 23 rfl rfl) _ _ (Tropic.spot_intro q14 q56 5 q17 23 rfl rfl) q74 q20
   have q161 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q159 2) _ q160
   have q163 := Tropic.Lin.ofZero _ _ false q55 _ (@Tropic.Lin.rzNeg q14 q56 _ (@Tropic.Lin.radd q14 q56 _ _ (@Tropic.spot_intro q14 q56 16 _ 23 rfl rfl) q55 _ (Tropic.spot_intro q14 q56 17 q55 23 rfl rfl) q26 _
     (Tropic.spot_intro q14 q56 18 q26 23 rfl rfl) (@Tropic.Op.subRow q14 q26 q55)))
   have q167 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q62) 2
   have q168 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q14 q56 1 q15 23 rfl rfl) _ _ (Tropic.spot_intro q14 q56 5 q17 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q20
   have q169 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q56 _ _ (Tropic.Mag.negUnit _ _ _ q158)) _ q168
   have q171 := fun (q166 : ¬Tropic.Cmp q14 (Scale.v G) q26 q15) => have q170 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q56 1 q15 23 rfl rfl) _ _ (Tropic.spot_intro q14 q56 18 q26 23 rfl rfl) q166 q20 _
     (Tropic.Mag.plus _ _ _ _ q167 _ q169) (@Tropic.checked q14 q56 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q170 :)
   have q172 := Tropic.Op.impApp _ _ (@Scale.res_approx G q26) (Classical.byContradiction q171)
   have q173 := @Iff.mp _ (¬Tropic.Cmp q14 (Scale.v G) q15 (q26 - q55)) (@Iff.refl _) q172
   have q174 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q62)
   have q209 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q14 q56 1 q15 23 rfl rfl) _ _ (Tropic.spot_intro q14 q56 2 q11 23 rfl rfl) q105 q20
   have q211 := Tropic.checked q14 q56 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) 23 rfl rfl
   have q213 := fun (q1 : ¬Ray.Near (nGoal G) (cast z r) q10) => have q90 := (fun (q89 : ¬Grow (nGoal G) 1 q50) => q1 (@Iff.mpr _ _ (@Iff.refl _) q89) :); have q91 := (@Iff.mp _ (Tropic.Cmp q14 q21 q15 q51) (@RTrop.grow G (nGoal G) 1 q50)
     (Classical.byContradiction q90) :); have q136 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q56 1 q15 23 rfl rfl) _ _ (Tropic.spot_intro q14 q56 13 q51 23 rfl rfl) q91 q20 (Tropic.Mag.rootMark q14 q21) :); have q139 := (fun
     (q117 : Tropic.Cmp q14 q68 q51 q25) => have q131 := (fun (q127 : Tropic.Good q14 true true q25) => Tropic.Step.cmp_link _ _ _ _ q117 (Tropic.Step.cmp_link _ _ _ _ q91 q20) (Tropic.Step.sign_zero _ _ q129 q127) :); have q133 := (fun
     (q121 : ¬Tropic.Cmp q14 q68 q25 q53) => have q122 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q56 15 q53 23 rfl rfl) q121 :); have q125 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 15))) q122 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) q124 :); have q126 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 q56 _ q25 _ (@Tropic.Lin.radd q14 q56 q54 _
     (@Tropic.spot_intro q14 q56 14 q54 23 rfl rfl) q53 _ (Tropic.spot_intro q14 q56 15 q53 23 rfl rfl) q25 _ (Tropic.spot_intro q14 q56 9 q25 23 rfl rfl) (@Tropic.Op.subRow q14 q25 q53))) _ q125 :); (Tropic.Lin.finish q14 q56 true q25 true
     (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.spot_intro q14 q56 9 q25 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))))) q126 0 (@Tropic.checked q14 q56 _ 23 rfl rfl) q131 :) :);
     have q134 := (Tropic.Step.cmp_link _ _ _ _ q117 (Tropic.Step.cmp_link _ _ _ _ q91 q20) :); have q135 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q133) q134 :); have q137 := (Tropic.Mag.plus _ _ _ _ q136 _
     (@Tropic.Mag.plus q14 q56 q21 _ (@Tropic.Mag.weak q14 q56 q21 q68 q51 _ (Tropic.spot_intro q14 q56 13 q51 23 rfl rfl) q25 _ (Tropic.spot_intro q14 q56 9 q25 23 rfl rfl) q117 (Tropic.Step.cmp_link _ _ _ _ q91 q20)
     (@Tropic.Mag.twoMark q14 q21)) _ (@Tropic.Mag.weak q14 q56 q21 q68 q25 _ (Tropic.spot_intro q14 q56 9 q25 23 rfl rfl) q53 _ (Tropic.spot_intro q14 q56 15 q53 23 rfl rfl) (Classical.byContradiction q133) q134
     (@Tropic.Mag.twoMark q14 q21))) :); have q138 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q56 15 q53 23 rfl rfl) _ _ (Tropic.spot_intro q14 q56 1 q15 23 rfl rfl) q120 q135 _ q137
     (@Tropic.checked q14 q56 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q138 :) :); have q140 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q56 9 q25 23 rfl rfl) q139 :); have q141 := (Tropic.Lin.plus _ _ _ _ _ q116
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q140 :); have q150 := (fun (q146 : Tropic.Good q14 true true q51) => Tropic.Step.cmp_link _ _ _ _ q91 q20 (Tropic.Step.sign_zero _ _ q148 q146) :); have q152 := (fun
     (q115 : ¬Tropic.Cmp q14 q68 q51 (Scale.R.val q48 ^ 2)) => have q144 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q14 q56 10 _ 23 rfl rfl) q115 :); have q145 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 10))) q144 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) q143 :); (Tropic.Lin.finish q14 q56 true q51 true (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.spot_intro q14 q56 13 q51 23 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))))) (Tropic.Lin.plus _ _ _ _ _ q141 _ q145) 0 (@Tropic.checked q14 q56 _ 23 rfl rfl) q150 :) :); have q154 := (fun
     (q114 : Tropic.Good q14 false false q55) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q152) (Tropic.Step.cmp_link _ _ _ _ q91 q20) (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q14 q55 _ 1 rfl) q114) :);
     have q155 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q14 q56 17 q55 23 rfl rfl) _ _ (@Tropic.spot_intro q14 q56 10 _ 23 rfl rfl) _ rfl q154 :); have q156 := (Tropic.Mag.ofUnit _ _ q11 _ q155 :);
     have q179 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q56 13 q51 23 rfl rfl) _ _ (@Tropic.spot_intro q14 q56 10 _ 23 rfl rfl) (Classical.byContradiction q152) (Tropic.Step.cmp_link _ _ _ _ q91 q20) (Tropic.Mag.twoMark q14
     (Scale.v G)) :); have q201 := (fun (q84 : Tropic.Promo q14 true q11 q21) => have q101 := (Tropic.Step.cmp_link _ q68 _ _ (Tropic.Step.promo_cmp _ _ _ _ q84) q66 :); have q102 := (Tropic.Mag.weak _ _ _ q68 _ _
     (Tropic.spot_intro q14 q56 7 q21 23 rfl rfl) _ _ (Tropic.spot_intro q14 q56 8 q23 23 rfl rfl) (Tropic.Step.cost_lb q14 q21) q101 (Tropic.Mag.rootMark q14 q68) :); have q103 := (Tropic.Mag.weak _ _ _ q68 _ _
     (Tropic.spot_intro q14 q56 2 q11 23 rfl rfl) _ _ (Tropic.spot_intro q14 q56 7 q21 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q84) q66 (Tropic.Mag.rootMark q14 q68) :); have q108 := (fun (q92 : Tropic.Cmp q14 q68 q23 q15) =>
     have q97 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q56 8 q23 23 rfl rfl) _ _ (Tropic.spot_intro q14 q56 1 q15 23 rfl rfl) q92 q96 (Tropic.Mag.rootMark q14 q68) :); have q98 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q14 q56 8 q23 23 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q93 _ q97) (@Tropic.checked q14 q56 _ 23 rfl rfl) :); have q99 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q14 q56 8 q23 23 rfl rfl) q98 :);
     have q100 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q68 _ q62) _ q99 :); have q104 := (Tropic.Mag.plus _ _ _ _ q100 _ (Tropic.Mag.plus _ _ _ _ q102 _ q103) :); have q107 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q14 q56 1 q15 23 rfl rfl) _ _ (Tropic.spot_intro q14 q56 2 q11 23 rfl rfl) q105 q20 _ q104 q106 :); (Tropic.Mag.finish _ _ q107 :) :); have q109 := (Tropic.Mag.weak _ _ _ q68 _ _
     (Tropic.spot_intro q14 q56 8 q23 23 rfl rfl) _ _ (Tropic.spot_intro q14 q56 7 q21 23 rfl rfl) (Tropic.Step.cost_ub _ _ q108) q96 (Tropic.Mag.twoMark q14 q11) :); have q175 := (Tropic.Mag.plus _ _ _ _ q174 _
     (@Tropic.Mag.plus q14 q56 _ _ (@Tropic.Mag.weak q14 q56 _ q68 q23 _ (Tropic.spot_intro q14 q56 8 q23 23 rfl rfl) q21 _ (Tropic.spot_intro q14 q56 7 q21 23 rfl rfl) (Tropic.Step.cost_ub _ _ q108) q96 (@Tropic.Mag.twoMark q14 _)) _
     (@Tropic.Mag.weak q14 q56 _ _ q21 _ (Tropic.spot_intro q14 q56 7 q21 23 rfl rfl) q15 _ (Tropic.spot_intro q14 q56 1 q15 23 rfl rfl) (@Scale.R.mod G _) q101 (@Tropic.Mag.rootMark q14 _))) :); have q176 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q14 q56 8 q23 23 rfl rfl) _ q175 (@Tropic.checked q14 q56 _ 23 rfl rfl) :); have q177 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q56 1 q15 23 rfl rfl) _ _
     (Tropic.spot_intro q14 q56 13 q51 23 rfl rfl) q91 q20 q176 :); have q178 := (Tropic.Mag.plus _ _ _ _ q177 _ (@Tropic.Mag.ofUnit q14 q56 _ _ q155) :); have q184 := (fun (q165 : Tropic.Cmp q14 q68 q55 (q26 - q55)) =>
     have q180 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.weak q14 q56 _ q68 q55 _ (Tropic.spot_intro q14 q56 17 q55 23 rfl rfl) _ _ (@Tropic.spot_intro q14 q56 16 _ 23 rfl rfl) q165 q154 (Tropic.Mag.twoMark q14 (Scale.v G))) 2 :);
     have q181 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q14 q56 _ _ _ _ (@Tropic.spot_intro q14 q56 16 _ 23 rfl rfl) q15 _ (Tropic.spot_intro q14 q56 1 q15 23 rfl rfl) q173 (@Tropic.Step.cmp_link q14 q68 q55 _ q165 q154)) _
     (Tropic.Mag.plus _ _ _ _ q179 _ q180) :); have q182 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q174 _ q178) _ q181 :); have q183 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q14 q56 16 _ 23 rfl rfl) _ _
     (Tropic.spot_intro q14 q56 1 q15 23 rfl rfl) q173 (@Tropic.Step.cmp_link q14 q68 q55 _ q165 q154) _ q182 (@Tropic.checked q14 q56 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q183 :) :);
     have q185 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q14 q56 16 _ 23 rfl rfl) q184 :); have q188 := (fun (q162 : ¬Tropic.Cmp q14 q68 q55 q26) => have q164 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q14 q56 18 q26 23 rfl rfl) q162 :); have q186 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18))) q164 (Tropic.Pack.spot (Nat.pow 23 16)) q185 :);
     (Tropic.Lin.finish q14 q56 false q55 true (Tropic.Pack.spot (Nat.pow 23 17)) (Tropic.spot_intro q14 q56 17 q55 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16))
     (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18))) (Tropic.Pack.spot (Nat.pow 23 16))))
     (Tropic.Lin.plus _ _ _ _ _ q163 _ q186) 0 (@Tropic.checked q14 q56 _ 23 rfl rfl) q154 :) :); have q189 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q56 17 q55 23 rfl rfl) _ _ (Tropic.spot_intro q14 q56 18 q26 23 rfl rfl)
     (Classical.byContradiction q188) q154 (Tropic.Mag.twoMark q14 q11) :); have q190 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q14 q56 q11 q68 q51 _ (Tropic.spot_intro q14 q56 13 q51 23 rfl rfl) _ _
     (@Tropic.spot_intro q14 q56 10 _ 23 rfl rfl) (Classical.byContradiction q152) (Tropic.Step.cmp_link _ _ _ _ q91 q20) (Tropic.Mag.twoMark q14 q11)) _ (Tropic.Mag.times _ _ _ _ q189 2) :); have q193 := (fun
     (q87 : Tropic.Cmp q14 q68 q21 q11) => have q111 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q109 _ q110) _ (@Tropic.Mag.plus q14 q56 q11 _ (@Tropic.Mag.weak q14 q56 q11 q68 q11 _
     (Tropic.spot_intro q14 q56 2 q11 23 rfl rfl) _ _ q67 (Tropic.Step.cost_lb q14 q11) q66 (Tropic.Mag.twoMark q14 q11)) _ (@Tropic.Mag.weak q14 q56 q11 q68 q21 _ (Tropic.spot_intro q14 q56 7 q21 23 rfl rfl) q11 _
     (Tropic.spot_intro q14 q56 2 q11 23 rfl rfl) q87 q101 (Tropic.Mag.twoMark q14 q11))) :); have q112 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q56 8 q23 23 rfl rfl) _ q111 (@Tropic.checked q14 q56 _ 23 rfl rfl) :);
     have q113 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q56 1 q15 23 rfl rfl) _ _ (Tropic.spot_intro q14 q56 13 q51 23 rfl rfl) q91 q20 q112 :); have q157 := (Tropic.Mag.plus _ _ _ _ q88 _
     (Tropic.Mag.plus _ _ _ _ q113 _ q156) :); have q191 := (Tropic.Mag.plus _ _ _ _ q157 _ (Tropic.Mag.plus _ _ _ _ q161 _ q190) :); have q192 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q56 1 q15 23 rfl rfl) _ _
     (Tropic.spot_intro q14 q56 5 q17 23 rfl rfl) q74 q20 _ q191 (@Tropic.checked q14 q56 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q192 :) :); have q194 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q14 q56 2 q11 23 rfl rfl) q193 :); have q198 := (fun (q85 : ¬Tropic.Promo q14 false q21 q22) => have q195 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q56 0 q22 23 rfl rfl) q85 :);
     have q196 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) q194 (Tropic.Pack.spot (Nat.pow 23 0)) q195 :); (Tropic.Lin.finish q14 q56 true q21 true (Tropic.Pack.spot (Nat.pow 23 7))
     (Tropic.spot_intro q14 q56 7 q21 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Lin.plus _ _ _ _ _ q86 _ q196) 0 (@Tropic.checked q14 q56 _ 23 rfl rfl)
     (Tropic.Step.promo_sign _ _ _ _ q84) :) :); have q199 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q198) :); have q200 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q56 0 q22 23 rfl rfl) _ _
     (Tropic.spot_intro q14 q56 1 q15 23 rfl rfl) q82 (Tropic.Step.cmp_link _ q68 _ _ q199 q101) _ (@Tropic.Mag.plus q14 q56 _ _ (@Tropic.Mag.plus q14 q56 _ _ q174 _ (@Tropic.Mag.scaleLB q14 q56 _ q21 _
     (Tropic.spot_intro q14 q56 8 q23 23 rfl rfl))) _ (@Tropic.Mag.plus q14 q56 _ _ (@Tropic.Mag.weak q14 q56 _ q68 q23 _ (Tropic.spot_intro q14 q56 8 q23 23 rfl rfl) q21 _ (Tropic.spot_intro q14 q56 7 q21 23 rfl rfl)
     (Tropic.Step.cost_ub _ _ q108) q96 (Tropic.Mag.twoMark q14 (Scale.v G))) _ (@Tropic.Mag.weak q14 q56 _ q68 q21 _ (Tropic.spot_intro q14 q56 7 q21 23 rfl rfl) q22 _ (Tropic.spot_intro q14 q56 0 q22 23 rfl rfl) q199 q101
     (Tropic.Mag.twoMark q14 (Scale.v G))))) (@Tropic.checked q14 q56 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q200 :) :); have q202 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q56 7 q21 23 rfl rfl) q201 :);
     have q207 := (fun (q83 : ¬Tropic.Promo q14 true q11 q22) => have q203 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q56 0 q22 23 rfl rfl) q83 :); have q204 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 7))) q202 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q203 :); have q205 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 q56 _ q11 _ (@Tropic.Lin.radd q14 q56 q22 _
     (@Tropic.spot_intro q14 q56 0 q22 23 rfl rfl) q21 _ (@Tropic.spot_intro q14 q56 7 q21 23 rfl rfl) q11 _ (Tropic.spot_intro q14 q56 2 q11 23 rfl rfl) (@Tropic.Op.subRow q14 q11 q21))) _ q204 :); (Tropic.Lin.finish q14 q56 true q11 true
     (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q14 q56 2 q11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) q205 0 (@Tropic.checked q14 q56 _ 23 rfl rfl) (@Iff.mp _ _
     (Tropic.Op.ltNot q14 (Tropic.Step.zero q14) q11) (@And.left _ _ (@Q_large _))) :) :); have q208 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q207) :); have q210 := (Tropic.Mag.weak _ _ _ q68 _ _
     (Tropic.spot_intro q14 q56 2 q11 23 rfl rfl) _ _ (Tropic.spot_intro q14 q56 0 q22 23 rfl rfl) q208 q66 (Tropic.Mag.twoMark q14 (Scale.v G)) :); have q212 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q14 q56 0 q22 23 rfl rfl) _ _ (Tropic.spot_intro q14 q56 1 q15 23 rfl rfl) q82 (Tropic.Step.cmp_link _ q68 _ _ q208 q66) _ (Tropic.Mag.plus _ _ _ _ q209 _ q210) q211 :); (Tropic.Mag.finish _ _ q212 :)
   exact Classical.byContradiction q213)

theorem reads_one (u : Pairing) :
    (HFinset.card ({u} : Reads) : ℝˢ) = 1 := by (suffices q0 : ∀ (capture : ℕ), ∀ (x3 : Bool × Fin capture), @Eq ℝ (Nat.cast (Finset.card {x3})) 1 from (by
                                                    set_option backward.isDefEq.respectTransparency false in
                                                    let q12 : (NSA.Obj.El Reads) := {u}
                                                    have q13 := @hnatCast._proof_1 ℝ Real.instNatCast (HFinset.card q12)
                                                    have q30 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q1)
                                                      (@Transfer.tr_std q1 Type Bool) :); have q28 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 506000000) q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                      (fixed ℕ) _ N _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                      (GermKit.U.standard Type) _ Bank _ (fun i => Fin (q2 i)) q4 q6 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q7 :); have q27 := (fun (q9 : Reidx q1)
                                                      (q10 : (i : ShelfModel.Sample) → Bool × Fin (q2 (q9.run i))) (q11 : Rep q9.stage u q10) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _
                                                      (fun i => Bool) (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std q9.stage Type Bool) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                      (GermKit.U.standard Type) _ Bank _ (fun i => Fin (q2 (q9.run i))) q14 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                      (@Transfer.Prog.models_empty q9.stage) (@Rep.reidx q1 _ _ _ q2 q3 q9))) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q15 :);
                                                      have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Pairing _ (fun i => Bool × Fin (q2 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) q16 :);
                                                      have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) Pairing _ u _ q10 q17 q11 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _
                                                      (@HFinset.instSingletonEl._proof_1 Pairing u) _ q18 :); have q20 := (@Transfer.Prog.models_push q9.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Pairing)
                                                      (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Pairing) q12 (fun i => ⟨PUnit.unit, Bool × Fin (q2 (q9.run i))⟩) (fun i =>
                                                      {q10 i}) q17 q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 Pairing q12) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                                      (HFinset.card q12) _ (fun i => Finset.card {q10 i}) (@Transfer.Prog.models_empty q9.stage) q21 :); have q23 := (Transfer.tr_eq _ _ (hnatCast (HFinset.card q12)) _ _ _
                                                      (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q22) (@Transfer.tr_std q9.stage ℝ 1) :); have q25 := (fun (q24 : ShelfModel.Sample) => q0 (q2 (q9.run q24)) (q10 q24) :);
                                                      (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q23 q25) :) :); (Transfer.discharge _ _ Pairing _ _ q8 q27 :) :);
                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q28 :)
                                                    exact Transfer.doneClose _ _ q30); clear u; intro capture u); simp

variable {d : Deck z.tray.lab} (base : d.base = z.call)
include base

theorem near (r) : z.cast r ≈ᵣ[nGoal G] d.Y r plus := by
  rw [Deck.Y, base, call, readSign_plus]
  exact z.horn_near r

set_option maxHeartbeats 4000000 in
theorem energy (r) :
    (z.X r).energy =ₐ[nGoal G] (d.Y r plus).energy := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   let q2 := Ray.energy (X z r)
   have q3 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
   have q4 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q3
   have q5 := @instHFiniteProdObj _ _ qi2 q4
   have q6 := @testable_prod _ _ instTestableLevel instTestableJog
   have q7 := @testable_prod _ _ qi3 (@testable_prod _ _ instTestableThrow q6)
   have q8 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
   have q9 := @instNonemptyElProdObj _ _ instNonemptyElThrow q8
   have q10 := @instNonemptyElProdObj _ _ qi4 q9
   let q11 := Ray.energy (Deck.Y d r plus)
   let q12 := Q 506000000
   have q14 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q15 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q14 }
   let q16 := Tropic.Step.one q15
   have q17 := @Nat.le_of_ble_eq_true (Nat.succ 509300000) 510000000 rfl
   let q18 := Q 509300000
   have q19 := @Iff.mp _ (¬Tropic.Cmp q15 q18 (Q 510000000) q16) (@Iff.refl _) (Q_gap q17)
   have q20 := Tropic.Step.cmp_link q15 (Scale.v G) (Q 510000000) q16 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q19)
   let q21 := Scale.R.val (Scale.res G q12)
   let q22 := q12 - q21
   let q23 := Tropic.Step.cost q15 q21
   let q24 := Scale.R.val (Ray.energy (cast z r))
   let q25 := Scale.R.val q2
   let q26 := q24 - q25
   let q27 := Scale.R.val q11
   let q28 := q25 - q27
   let q29 := Scale.R.val (Scale.res G q18)
   let q30 := q24 - q27
   let q31 := q18 - q29
   let q32 : (Tropic.Basis q15) := { base := 13, env := Tropic.fork q15 8 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q22) fun h => q16) (Tropic.fork q15 2 (fun h => q23) fun h => q21)) (Tropic.fork q15 5
                                       (Tropic.fork q15 4 (fun h => Q 510000000) fun h => q12) (Tropic.fork q15 6 (fun h => Tropic.Step.cost q15 q12) (Tropic.fork q15 7 (fun h => q18) fun h => Tropic.Step.cost q15 q18))))
                                       (Tropic.fork q15 12 (Tropic.fork q15 10 (Tropic.fork q15 9 (fun h => q26) fun h => q28) (Tropic.fork q15 11 (fun h => Tropic.Step.cost q15 q29) fun h => q29)) (Tropic.fork q15 14 (Tropic.fork q15 13
     (fun h => q27) fun h => q25) (Tropic.fork q15 15 (fun h => q24) (Tropic.fork q15 16 (fun h => q30) fun h => q31)))) }
   have q33 := Tropic.spot_intro q15 q32 4 (Q 510000000) 13 rfl rfl
   let q34 := Tropic.Mag.join q15 q18 (Scale.v G)
   let q35 := Tropic.Mag.join q15 q34 q12
   have q36 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q15 q35)
   have q37 := Tropic.Mag.weak _ _ _ _ _ _ q33 _ _ (Tropic.spot_intro q15 q32 1 q16 13 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q19) (Tropic.Mag.rightMark _ _ _ _ q36)
   have q38 := Tropic.checked q15 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 4))))) 13 rfl rfl
   have q39 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q32 1 q16 13 rfl rfl) _ _ q33 q19 q20 _ q37 q38
   have q40 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q15 q32 1 q16 13 rfl rfl)
   have q41 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q15 q35)
   have q42 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q15 q32 6 _ 13 rfl rfl) q41
   have q45 := fun (q43 : Tropic.Good q15 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q15 true true q12) (Tropic.Op.ltNot q15 (Tropic.Step.zero q15) q12) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q15 q12 true q43)
   have q46 := Tropic.spot_intro q15 q32 6 (Tropic.Step.cost q15 q12) 13 rfl rfl
   let q47 := Tropic.Step.two q15
   have q48 := Tropic.Mag.weak _ _ _ q47 _ _ (Tropic.spot_intro q15 q32 5 q12 13 rfl rfl) _ _ q46 (Tropic.Step.cost_lb q15 q12) q45 (Tropic.Mag.twoMark q15 q35)
   have q49 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q35 _ q40) _ (Tropic.Mag.plus _ _ _ _ q42 _ q48)
   have q51 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q15 q32 8 _ 13 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q36)
   have q52 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 509300000 rfl
   have q53 := @Iff.mp _ (¬Tropic.Cmp q15 q12 q18 q16) (@Iff.refl _) (Q_gap q52)
   have q54 := Tropic.Mag.weak _ _ _ q47 _ _ (Tropic.spot_intro q15 q32 7 q18 13 rfl rfl) _ _ (@Tropic.spot_intro q15 q32 8 _ 13 rfl rfl) (Tropic.Step.cost_lb q15 q18) (Tropic.Step.cmp_z _ _ _ _ q53) (Tropic.Mag.twoMark q15 q35)
   have q55 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q35 _ q40) _ (Tropic.Mag.plus _ _ _ _ q51 _ q54)
   have q56 := Tropic.checked q15 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))))) 13 rfl rfl
   have q57 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q32 1 q16 13 rfl rfl) _ _ (Tropic.spot_intro q15 q32 7 q18 13 rfl rfl) q53 q20 _ q55 q56
   have q59 := fun (q13 : ¬Tropic.Cmp q15 (Scale.v G) q12 q16) => have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q32 1 q16 13 rfl rfl) _ _ (Tropic.spot_intro q15 q32 5 q12 13 rfl rfl) q13 q20 _ q49
     (@Tropic.checked q15 q32 _ 13 rfl rfl) :); have q58 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q39 q50) q57 :); (Tropic.Mag.finish _ _ q58 :)
   have q60 := Tropic.Op.impApp _ _ (@Scale.res_approx G q12) (Classical.byContradiction q59)
   have q61 := @Iff.mp _ (¬Tropic.Cmp q15 (Scale.v G) q16 q22) (@Iff.refl _) q60
   have q63 := Tropic.Lin.ofZero _ _ false q21 _ (@Tropic.Lin.rzNeg q15 q32 _ (@Tropic.Lin.radd q15 q32 q22 _ (@Tropic.spot_intro q15 q32 0 q22 13 rfl rfl) q21 _ (Tropic.spot_intro q15 q32 3 q21 13 rfl rfl) q12 _
     (Tropic.spot_intro q15 q32 5 q12 13 rfl rfl) (@Tropic.Op.subRow q15 q12 q21)))
   have q67 := fun (q65 : Tropic.Cmp q15 q29 q16 q26) => Iff.mp (@Iff.refl _) (@cast_energy _ qi1 _ _ _ _ qi2 qi3 qi4 pos z r) (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q65)
   have q69 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q15 q32 10 q28 13 rfl rfl) _ _ (Tropic.spot_intro q15 q32 13 q27 13 rfl rfl) _ _ (Tropic.spot_intro q15 q32 14 q25 13 rfl rfl) (Tropic.Op.subRow q15 q25 q27)
   have q70 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q15 q32 9 q26 13 rfl rfl) _ _ (Tropic.spot_intro q15 q32 14 q25 13 rfl rfl) _ _ (Tropic.spot_intro q15 q32 15 q24 13 rfl rfl) (Tropic.Op.subRow q15 q24 q25)
   have q71 := Tropic.Lin.rzPlus _ _ _ q70 _ (@Tropic.Lin.rzNeg q15 q32 _ (@Tropic.Lin.radd q15 q32 q30 _ (@Tropic.spot_intro q15 q32 16 q30 13 rfl rfl) q27 _ (Tropic.spot_intro q15 q32 13 q27 13 rfl rfl) q24 _
     (Tropic.spot_intro q15 q32 15 q24 13 rfl rfl) (@Tropic.Op.subRow q15 q24 q27)))
   have q72 := Tropic.Lin.ofZero _ _ false q28 _ (Tropic.Lin.rzPlus _ _ _ q69 _ q71)
   have q76 := Ray.Near.energy (@near _ qi1 _ _ _ _ qi2 qi3 qi4 pos _ _ base r) (@cast_mild _ qi1 _ _ _ _ qi2 qi3 qi4 pos z r)
   have q78 := fun (q75 : Tropic.Cmp q15 q21 q16 q30) => Iff.mp (@Iff.refl _) q76 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q75)
   have q91 := Tropic.Mag.ofUnit _ _ q29 _ (Tropic.Mag.negUnit _ _ _ q40)
   have q94 := fun (q92 : Tropic.Good q15 false false q23) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q92)
   have q101 := Tropic.Mag.twoMark q15 (Tropic.Mag.join q15 q29 q12)
   have q109 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 q32 _ _ q40) _ (@Tropic.Mag.marked q15 q32 _ q29 _ (@Tropic.spot_intro q15 q32 11 _ 13 rfl rfl) (@Tropic.Mag.leftMark q15 _ q29 q12 (@Tropic.Mag.rootMark q15 _)))
   have q114 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q15 q34)
   have q115 := Tropic.Mag.weak _ _ _ _ _ _ q33 _ _ (Tropic.spot_intro q15 q32 1 q16 13 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q19) q114
   have q116 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q32 1 q16 13 rfl rfl) _ _ q33 q19 q20 _ q115 q38
   have q117 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q34 _ q40) _ (@Tropic.Mag.plus q15 q32 q34 _ (@Tropic.Mag.marked q15 q32 q34 q18 _ (@Tropic.spot_intro q15 q32 8 _ 13 rfl rfl) (@Tropic.Mag.leftMark q15 q34 q18 _
     (Tropic.Mag.rootMark q15 q34))) _ (@Tropic.Mag.weak q15 q32 q34 q47 q18 _ (Tropic.spot_intro q15 q32 7 q18 13 rfl rfl) _ _ (@Tropic.spot_intro q15 q32 8 _ 13 rfl rfl) (Tropic.Step.cost_lb q15 q18) (Tropic.Step.cmp_z _ _ _ _ q53)
     (@Tropic.Mag.twoMark q15 q34)))
   have q120 := fun (q113 : ¬Tropic.Cmp q15 (Scale.v G) q18 q16) => have q118 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q32 1 q16 13 rfl rfl) _ _ (Tropic.spot_intro q15 q32 7 q18 13 rfl rfl) q113 q20 _ q117 q56 :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q116 q118) :)
   have q121 := Tropic.Op.impApp _ _ (@Scale.res_approx G q18) (Classical.byContradiction q120)
   have q122 := @Iff.mp _ (¬Tropic.Cmp q15 (Scale.v G) q16 q31) (@Iff.refl _) q121
   have q124 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q15 q32 1 q16 13 rfl rfl) _ _ (Tropic.spot_intro q15 q32 7 q18 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q20
   have q127 := fun (q112 : Tropic.Promo q15 true q18 q31) => have q123 := (Tropic.Step.cmp_link _ q47 _ _ (Tropic.Step.promo_cmp _ _ _ _ q112) (Tropic.Step.cmp_z _ _ _ _ q53) :); have q125 := (Tropic.Mag.weak _ _ _ q47 _ _
     (Tropic.spot_intro q15 q32 7 q18 13 rfl rfl) _ _ (Tropic.spot_intro q15 q32 17 q31 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q112) (Tropic.Step.cmp_z _ _ _ _ q53) (Tropic.Mag.twoMark q15 (Scale.v G)) :);
     have q126 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q32 17 q31 13 rfl rfl) _ _ (Tropic.spot_intro q15 q32 1 q16 13 rfl rfl) q122 q123 _ (Tropic.Mag.plus _ _ _ _ q124 _ q125) (@Tropic.checked q15 q32 _ 13 rfl rfl) :);
     (Tropic.Mag.finish _ _ q126 :)
   have q128 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q15 q32 17 q31 13 rfl rfl) q127
   have q132 := fun (q110 : ¬Tropic.Promo q15 true q18 q29) => have q111 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q15 q32 12 q29 13 rfl rfl) q110 :); have q129 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 12))) q111 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 17))) q128 :); have q130 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q15 q32 _ q18 _ (@Tropic.Lin.radd q15 q32 q31 _
     (@Tropic.spot_intro q15 q32 17 q31 13 rfl rfl) q29 _ (Tropic.spot_intro q15 q32 12 q29 13 rfl rfl) q18 _ (Tropic.spot_intro q15 q32 7 q18 13 rfl rfl) (@Tropic.Op.subRow q15 q18 q29))) _ q129 :);
     (Tropic.Lin.finish q15 q32 true q18 true (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.spot_intro q15 q32 7 q18 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 17)) (Tropic.Pack.spot
        (Nat.pow 13 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 17))))) q130 0
        (@Tropic.checked q15 q32 _ 13 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q15 _ q18) (@And.left _ _ (@Q_large _))) :)
   have q133 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q132)
   have q134 := Tropic.Step.cmp_link _ q47 _ _ q133 (Tropic.Step.cmp_z _ _ _ _ q53)
   have q135 := Tropic.Mag.weak _ _ _ q47 _ _ (Tropic.spot_intro q15 q32 12 q29 13 rfl rfl) _ _ (@Tropic.spot_intro q15 q32 11 _ 13 rfl rfl) (Tropic.Step.cost_lb q15 q29) q134 q101
   have q136 := Tropic.Mag.plus _ _ _ _ q135 _ (@Tropic.Mag.weak q15 q32 _ q47 q18 _ (Tropic.spot_intro q15 q32 7 q18 13 rfl rfl) q29 _ (Tropic.spot_intro q15 q32 12 q29 13 rfl rfl) q133 (Tropic.Step.cmp_z _ _ _ _ q53) q101)
   have q137 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q32 1 q16 13 rfl rfl) _ _ (Tropic.spot_intro q15 q32 7 q18 13 rfl rfl) q53 q20 _ (Tropic.Mag.plus _ _ _ _ q109 _ q136) (@Tropic.checked q15 q32 _ 13 rfl rfl)
   have q148 := fun (q1 : ¬AlmostEq (nGoal G) q2 q11) => have q80 := (fun (q79 : ¬Grow (nGoal G) 1 (q2 - q11)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q79) :); have q81 := (@Iff.mp _ (Tropic.Cmp q15 q21 q16 q28) (@RTrop.grow G _ _ _)
     (Classical.byContradiction q80) :); have q84 := (fun (q74 : Tropic.Cmp q15 q47 q28 q30) => have q82 := (Tropic.Step.cmp_link _ _ _ _ q74 (Tropic.Step.cmp_link _ _ _ _ q81 q20) :); have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q15 q32 16 q30 13 rfl rfl) _ _ (Tropic.spot_intro q15 q32 1 q16 13 rfl rfl) q78 q82 _ (@Tropic.Mag.plus q15 q32 q21 _ (@Tropic.Mag.weak q15 q32 q21 q21 q16 _ (Tropic.spot_intro q15 q32 1 q16 13 rfl rfl) q28 _
     (Tropic.spot_intro q15 q32 10 q28 13 rfl rfl) q81 q20 (@Tropic.Mag.rootMark q15 q21)) _ (@Tropic.Mag.weak q15 q32 q21 q47 q28 _ (Tropic.spot_intro q15 q32 10 q28 13 rfl rfl) q30 _ (Tropic.spot_intro q15 q32 16 q30 13 rfl rfl) q74
     (Tropic.Step.cmp_link _ _ _ _ q81 q20) (@Tropic.Mag.twoMark q15 q21))) (@Tropic.checked q15 q32 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q83 :) :); have q85 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q15 q32 16 q30 13 rfl rfl) q84 :); have q88 := (fun (q68 : ¬Tropic.Cmp q15 q47 q28 q26) => have q73 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q15 q32 9 q26 13 rfl rfl) q68 :);
     have q86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9))) q73 (Tropic.Pack.spot (Nat.pow 13 16)) q85 :); (Tropic.Lin.finish q15 q32 false q28 false (Tropic.Pack.spot (Nat.pow 13 10))
     (Tropic.spot_intro q15 q32 10 q28 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 10)) (Tropic.Pack.spot (Nat.pow 13 13))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 9)) (Tropic.Pack.spot (Nat.pow 13 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 16)) (Tropic.Pack.spot (Nat.pow 13 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9))) (Tropic.Pack.spot
     (Nat.pow 13 16)))) (Tropic.Lin.plus _ _ _ _ _ q72 _ q86) 0 (@Tropic.checked q15 q32 _ 13 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ q81 q20) :) :); have q89 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q88)
     (Tropic.Step.cmp_link _ _ _ _ q81 q20) :); have q98 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q32 10 q28 13 rfl rfl) _ _ (Tropic.spot_intro q15 q32 9 q26 13 rfl rfl) (Classical.byContradiction q88)
     (Tropic.Step.cmp_link _ _ _ _ q81 q20) (Tropic.Mag.twoMark q15 q29) :); have q100 := (fun (q90 : Tropic.Cmp q15 q47 q23 q16) => have q95 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q32 2 q23 13 rfl rfl) _ _
     (Tropic.spot_intro q15 q32 1 q16 13 rfl rfl) q90 q94 (Tropic.Mag.twoMark q15 q29) :); have q96 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q15 q32 2 q23 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q91 _ q95)
     (@Tropic.checked q15 q32 _ 13 rfl rfl) :); have q97 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q32 1 q16 13 rfl rfl) _ _ (Tropic.spot_intro q15 q32 10 q28 13 rfl rfl) q81 q20 q96 :);
     have q99 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q32 9 q26 13 rfl rfl) _ _ (Tropic.spot_intro q15 q32 1 q16 13 rfl rfl) q67 q89 _ (Tropic.Mag.plus _ _ _ _ q97 _ q98) (@Tropic.checked q15 q32 _ 13 rfl rfl) :);
     (Tropic.Mag.finish _ _ q99 :) :); have q102 := (Tropic.Mag.weak _ _ _ q47 _ _ (Tropic.spot_intro q15 q32 2 q23 13 rfl rfl) _ _ (Tropic.spot_intro q15 q32 3 q21 13 rfl rfl) (Tropic.Step.cost_ub _ _ q100) q94 q101 :);
     have q103 := (Tropic.Mag.plus _ _ _ _ q102 _ (@Tropic.Mag.marked q15 q32 _ q12 _ q46 (@Tropic.Mag.rightMark q15 _ q29 q12 (@Tropic.Mag.rootMark q15 _))) :); have q139 := (fun (q64 : Tropic.Cmp q15 q47 q21 q12) =>
     have q104 := (Tropic.Mag.plus _ _ _ _ q103 _ (@Tropic.Mag.plus q15 q32 _ _ (@Tropic.Mag.weak q15 q32 _ q47 q12 _ (Tropic.spot_intro q15 q32 5 q12 13 rfl rfl) _ _ q46 (Tropic.Step.cost_lb q15 q12) q45 q101) _
     (@Tropic.Mag.weak q15 q32 _ q47 q21 _ (Tropic.spot_intro q15 q32 3 q21 13 rfl rfl) q12 _ (Tropic.spot_intro q15 q32 5 q12 13 rfl rfl) q64 (@Tropic.Step.cmp_link q15 q47 q23 q21 (Tropic.Step.cost_ub _ _ q100) q94) q101)) :);
     have q105 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q15 q32 2 q23 13 rfl rfl) _ q104 (@Tropic.checked q15 q32 _ 13 rfl rfl) :); have q106 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q32 1 q16 13 rfl rfl) _ _
     (Tropic.spot_intro q15 q32 10 q28 13 rfl rfl) q81 q20 q105 :); have q107 := (Tropic.Mag.plus _ _ _ _ q106 _ (@Tropic.Mag.weak q15 q32 _ q47 q28 _ (Tropic.spot_intro q15 q32 10 q28 13 rfl rfl) q26 _
     (Tropic.spot_intro q15 q32 9 q26 13 rfl rfl) (Classical.byContradiction q88) (Tropic.Step.cmp_link _ _ _ _ q81 q20) q101) :); have q108 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q32 9 q26 13 rfl rfl) _ _
     (Tropic.spot_intro q15 q32 1 q16 13 rfl rfl) q67 q89 _ q107 (@Tropic.checked q15 q32 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q108 q137) :) :); have q140 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q15 q32 5 q12 13 rfl rfl) q139 :); have q143 := (Tropic.Step.cmp_link _ q47 _ _ (Tropic.Step.cost_ub _ _ q100) q94 :); have q145 := (fun (q62 : ¬Tropic.Cmp q15 q47 q21 q22) =>
     have q141 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q15 q32 0 q22 13 rfl rfl) q62 :); have q142 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q140 (Tropic.Pack.spot
     (Nat.pow 13 0)) q141 :); (Tropic.Lin.finish q15 q32 false q21 true (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q15 q32 3 q21 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.spot (Nat.pow 13 0))))
     (Tropic.Lin.plus _ _ _ _ _ q63 _ q142) 0 (@Tropic.checked q15 q32 _ 13 rfl rfl) q143 :) :); have q146 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q145) q143 :); have q147 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) q61 q146 _ (@Tropic.Mag.plus q15 q32 _ _ (@Tropic.Mag.plus q15 q32 _ _ (@Tropic.Mag.ofUnit q15 q32 _ _ (Tropic.Mag.negUnit _ _ _ q40)) _
     (@Tropic.Mag.scaleLB q15 q32 _ q21 _ (Tropic.spot_intro q15 q32 2 q23 13 rfl rfl))) _ (@Tropic.Mag.plus q15 q32 _ _ (@Tropic.Mag.weak q15 q32 _ q47 q23 _ (Tropic.spot_intro q15 q32 2 q23 13 rfl rfl) q21 _
     (Tropic.spot_intro q15 q32 3 q21 13 rfl rfl) (Tropic.Step.cost_ub _ _ q100) q94 (Tropic.Mag.twoMark q15 (Scale.v G))) _ (@Tropic.Mag.weak q15 q32 _ q47 q21 _ (Tropic.spot_intro q15 q32 3 q21 13 rfl rfl) q22 _
     (Tropic.spot_intro q15 q32 0 q22 13 rfl rfl) (Classical.byContradiction q145) q143 (Tropic.Mag.twoMark q15 (Scale.v G))))) (@Tropic.checked q15 q32 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q147 :)
   exact Classical.byContradiction q148)

set_option maxHeartbeats 4000000 in
theorem soot_bound (u : Pairing) (b a : ℝˢ) (m : G.Mod a) (l : a ≤ b/2) :
    burn (d.X u plus) b ≤ₐ[nGoal G] smoke (z.X {u}) a := by
  change burn (d.Y {u} plus) b ≤ₐ[_] _
  have h : burn (z.cast {u}) b ≤ smoke (z.cast {u}) a := by
    unfold burn smoke
    (suffices q0 : ∀ (w : NSA.Obj.El (Samples T)), Flag.pair (Flag.rescore (Sector.see (piece z w) ((X z {u}).val (ifst w))) (peeling G b).run (peeling G b).mono (peeling G b).mod (peeling G b).legal) (Flag.rescore (Sector.see (piece z w)
       ((X z {u}).val (ifst w))) (peeling G b).run (peeling G b).mono (peeling G b).mod (peeling G b).legal) ≤ Flag.excess (Sector.see (piece z w) ((X z {u}).val (ifst w))) 0 (Scale.res G a) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 qi3 qi4
        have q1 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
        have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q1
        have q3 := @instHFiniteProdObj _ _ qi2 q2
        have q4 := @testable_prod _ _ instTestableLevel instTestableJog
        have q5 := @testable_prod _ _ qi3 (@testable_prod _ _ instTestableThrow q4)
        have q6 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
        have q7 := @instNonemptyElProdObj _ _ instNonemptyElThrow q6
        have q8 := @instNonemptyElProdObj _ _ qi4 q7
        have q9 := @smoke._proof_1 G κ C (Tray.lab (tray z)) (cast z {u}) a
        have q10 := @id (∀ (w : NSA.Obj.El (Tray.lab (tray z)).Ω), Flag.pair ((Ray.bend (cast z {u}) (peeling G b)).val w) ((Ray.bend (cast z {u}) (peeling G b)).val w) ≤ Flag.excess ((cast z {u}).val w) 0 (Scale.res G a)) q0
        exact Stat.le (@Ray.stat_energy G κ C _ _) (eval_stat q9) q10)); intro w
    rw [show G.res a = G.res' a m from rfl]
    unfold Flag.excess
    let L := (z.piece w).see (z.X {u} (ifst w))
    (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → (peeling G b).run x * (peeling G b).run x ≤ max (x + -a - 0) 0 ^ 2 + max (0 + -a - x) 0 ^ 2 from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 qi3 qi4
        have q1 := @Stage.Eval.x G κ C (Sector.obj (piece z w)) L L (stageOf L L)
        have q2 := @Stage.Eval.zero G κ C (Sector.obj (piece z w)) L L (stageOf L L)
        have q3 := Stage.Eval.tail q1 q2 (Stage.Scalar.neg (Stage.scalar_rep _ m))
        have q4 := Stage.Eval.tail q2 q1 (Stage.Scalar.neg (Stage.scalar_rep _ m))
        have q5 := Stage.Eval.rescore q1 _ (@Curve.mono G (peeling G b)) (@Curve.mod G (peeling G b)) (@Curve.legal G (peeling G b))
        have q6 := Stage.le (Stage.Eval.pair q5 q5) (Stage.Val.add q3 q4)
        exact Stage.finish _ q6 q0))
    intro x; intros; dsimp [peeling,peel]; (set_option backward.isDefEq.respectTransparency false in
                                            let q2 := fixed ℝ
                                            let q3 := |b| / 2
                                            let q4 := x - q3
                                            let q5 := max 0 q4
                                            let q6 := x + q3
                                            let q7 := min 0 q6
                                            let q8 := q5 + q7
                                            let q9 := q8 * q8
                                            let q10 := x + -a - 0
                                            let q11 := max q10 0
                                            let q12 := q11 ^ 2
                                            let q13 := 0 + -a - x
                                            let q14 := max q13 0
                                            let q15 := q14 ^ 2
                                            let q16 := q12 + q15
                                            have q17 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q18 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q17 }
                                            have q19 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q18))
                                            have q20 := @Cash.Proof.preB _ (Tropic.X.NF.setup q18) q14 _ _ _ 1 1 q19
                                            have q21 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
                                            let q22 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q14 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q18))
                                            let q23 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q22
                                            let q24 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q14 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q18))
                                            let q25 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q24
                                            have q26 := Tropic.X.NF.mul q18 q14 q14 q15 q23 q23 q25 (Tropic.Op.powTwo q18 q14) (Tropic.X.NF.atom q18 q14) (Tropic.X.NF.atom q18 q14) q21
                                            have q27 := Tropic.Step.square q18 q14 q15 (Tropic.Op.powTwo q18 q14)
                                            let q28 := Tropic.Op.sub q18 q9 q16
                                            have q29 := Tropic.X.D.good q18 true q28 false q15 q25 q26 q27
                                            let q30 := Tropic.Op.mul q18 q5 q7
                                            let q31 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q7 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q18))
                                            have q32 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q31
                                            have q33 := @Cash.Proof.preL _ (Tropic.X.NF.setup q18) q5 _ _ _ 1 q32
                                            have q34 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 (@Eq.refl Bool true)
                                            let q35 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q5 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q18))
                                            let q36 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q35
                                            let q37 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q31
                                            let q38 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q5 (nat_lit 1) q31
                                            let q39 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q38
                                            have q40 := Tropic.X.NF.mul q18 q5 q7 q30 q36 q37 q39 (@Eq.refl (NSA.Obj.El q2) q30) (Tropic.X.NF.atom q18 q5) (Tropic.X.NF.atom q18 q7) q34
                                            let q41 := Tropic.Step.zero q18
                                            have q42 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q36
                                            have q43 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) _ (Tropic.Op.subRow q18 q5 q41) (Tropic.X.NF.atom q18 q5) rfl q42
                                            have q44 := Tropic.X.D.good _ true q5 false _ _ q43 (Tropic.Op.maxX q18 q41 q4)
                                            have q45 := Tropic.X.D.donePos _ _ _ _ q44 (Tropic.X.NF.atom q18 q5)
                                            have q46 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q47 := Tropic.X.D.good _ true q7 false _ _ (@Tropic.X.NF.sub q18 q41 q7 _ _ q37 _ (@Tropic.Op.subRow q18 q41 q7) rfl (Tropic.X.NF.atom q18 q7) q46) (Tropic.Op.minX q18 q41 q6)
                                            have q48 := Tropic.X.D.doneNeg _ _ _ _ _ q47 (Tropic.X.NF.atom q18 q7) q46
                                            have q49 := Tropic.X.D.good _ _ q28 true _ _ q40 (Tropic.Step.prod_sign _ _ _ q30 rfl _ _ q45 q48)
                                            have q50 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q51 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q31
                                            have q52 := @Cash.Proof.preR _ (Tropic.X.NF.setup q18) q5 _ _ _ 1 q51
                                            have q53 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q52 rfl
                                            have q54 := @Cash.Proof.preB _ (Tropic.X.NF.setup q18) q7 _ _ _ 1 1 q19
                                            have q55 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
                                            let q56 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q7 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q18))
                                            let q57 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q56
                                            have q58 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q39 q57
                                            have q59 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q53 q55 q58
                                            let q60 := Tropic.Op.mul q18 q7 q8
                                            have q61 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q36 q37
                                            let q62 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q36 q37
                                            have q63 := Tropic.X.NF.add q18 q5 q7 q8 q36 q37 q62 rfl (Tropic.X.NF.atom q18 q5) (Tropic.X.NF.atom q18 q7) q61
                                            have q64 := Tropic.X.NF.mul _ q7 q8 q60 _ _ _ (@Eq.refl (NSA.Obj.El q2) q60) (Tropic.X.NF.atom q18 q7) q63 q59
                                            let q68 := Tropic.Step.two q18
                                            let q69 := Tropic.Op.mul q18 q5 q5
                                            have q70 := Tropic.Step.square q18 q11 q12 (Tropic.Op.powTwo q18 q11)
                                            have q71 := @Cash.Proof.preB _ (Tropic.X.NF.setup q18) q11 _ _ _ 1 1 q19
                                            have q72 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q71 rfl
                                            let q73 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q11 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q18))
                                            let q74 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q73
                                            let q75 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q11 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q18))
                                            let q76 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q75
                                            have q77 := Tropic.X.NF.mul q18 q11 q11 q12 q74 q74 q76 (Tropic.Op.powTwo q18 q11) (Tropic.X.NF.atom q18 q11) (Tropic.X.NF.atom q18 q11) q72
                                            have q78 := Tropic.X.D.good q18 true q28 false q12 q76 q77 q70
                                            have q79 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q76 q25
                                            let q81 := Tropic.Op.mul q18 q5 q8
                                            have q82 := @Cash.Proof.preB _ (Tropic.X.NF.setup q18) q5 _ _ _ 1 1 q19
                                            have q83 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q82 rfl
                                            let q84 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q5 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q18))
                                            let q85 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q84
                                            have q86 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q85 q39
                                            have q87 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q83 q34 q86
                                            have q88 := Tropic.X.NF.mul q18 q5 q8 q81 q36 q62 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q39 q85) (@Eq.refl (NSA.Obj.El q2) q81) (Tropic.X.NF.atom q18 q5) q63 q87
                                            have q93 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q94 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18))
                                            let q95 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q38
                                            let q96 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q84
                                            have q97 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q39 q85 q95 q96 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18))
                                              (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q50 q93 q94
                                            have q99 := Tropic.Op.flipMul _ _ _ _ (Tropic.Op.divRow q18 (|b|) 2)
                                            have q100 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q18 2)
                                            let q101 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (|b|) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q18))
                                            have q102 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q101
                                            have q103 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q102 rfl
                                            let q104 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 1⟩) q101
                                            have q105 := Tropic.X.NF.scale q18 (|b|) q3 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q101) q104 1 1 0 1 rfl (Tropic.Op.scaleMul _ _ _ _ _ _ q99 q100)
                                              (Tropic.X.NF.atom q18 (|b|)) q103
                                            let q106 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q18) x (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18)))
                                            have q107 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q106 q104
                                            have q108 := Tropic.X.NF.add q18 x q3 q6 q106 q104 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q104 q106) rfl (Tropic.X.NF.atom q18 x) q105 q107
                                            have q109 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q104 q106
                                            have q110 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q106
                                            have q111 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q46 q110
                                            have q112 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q111 q109
                                            have q113 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q18 q6 q7) q108 (Tropic.X.NF.atom q18 q7) q112
                                            have q114 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q35
                                            have q115 := @Cash.Proof.preL (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (|b|) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q35 q35 1 q114
                                            have q116 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q115 (@Eq.refl Bool true)
                                            have q117 := @Cash.Proof.preL _ (Tropic.X.NF.setup q18) (|b|) _ _ _ 1 q32
                                            have q118 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q117 rfl
                                            let q119 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (|b|) (nat_lit 1) q35
                                            let q120 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 1⟩) q119
                                            let q121 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (|b|) (nat_lit 1) q31
                                            let q122 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 1⟩) q121
                                            have q123 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q120 q122
                                            have q124 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q116 q118 q123
                                            have q125 := @Cash.Proof.preL _ (Tropic.X.NF.setup q18) x _ _ _ 1 q114
                                            have q126 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q125 (@Eq.refl Bool true)
                                            have q127 := @Cash.Proof.preL _ (Tropic.X.NF.setup q18) x _ _ _ 1 q32
                                            have q128 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q127 rfl
                                            let q129 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q18) x (nat_lit 1) q35
                                            let q130 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q129
                                            let q131 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q18) x (nat_lit 1) q31
                                            let q132 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q131
                                            have q133 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q130 q132
                                            have q134 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q126 q128 q133
                                            have q135 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q52 rfl
                                            have q136 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q54 rfl
                                            let q137 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q56
                                            have q138 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q95 q137
                                            have q139 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q135 q136 q138
                                            let q140 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q130 q132
                                            let q141 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q95 q137
                                            have q142 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q140 q141
                                            have q143 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q134 q139 q142
                                            let q144 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q120 q122
                                            have q145 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q144 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q141 q140)
                                            have q146 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q124 q143 q145
                                            let q148 := Tropic.Op.sub q18 q41 q7
                                            let q157 := Tropic.Op.sub q18 q6 q7
                                            have q158 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.mul q18 q157 q8)
                                            have q161 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q38 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                            have q162 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q96 q137
                                            let q163 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 2, 0⟩) q38
                                            let q164 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q96 q137
                                            have q165 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q163 q164
                                            have q166 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q161 q162 q165
                                            let q167 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q163 q164
                                            have q168 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q167 q140
                                            have q169 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q166 q168
                                            let q170 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q167 q140
                                            have q171 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q170 q144
                                            have q172 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q169 q171
                                            have q173 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q76 q170
                                            have q174 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q76 q170) q144
                                            have q175 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q173 q174
                                            let q177 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q18) a (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q18))
                                            have q178 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q177 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q179 := Tropic.X.NF.sub _ q41 _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) _ _ (Tropic.Op.negRow q18 a) rfl (Tropic.X.NF.atom q18 a) q178
                                            let q180 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q177
                                            have q181 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q180
                                            have q182 := Tropic.X.NF.add q18 q41 (-a) (0 + -a) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q180 q180 rfl rfl q179 q181
                                            have q183 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q18) x (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q184 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q180
                                            have q185 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q183 q184
                                            have q186 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q18 (0 + -a) x) q182 (Tropic.X.NF.atom q18 x) q185
                                            have q187 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q177 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q188 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q18) x (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q189 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q23
                                            have q190 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q188 q189
                                            have q191 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q23
                                            have q192 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q187 q190 q191
                                            have q193 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q18 q14 q13) (Tropic.X.NF.atom q18 q14) q186 q192
                                            have q194 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q22
                                            have q195 := @Cash.Proof.preR _ (Tropic.X.NF.setup q18) x _ _ _ 1 q194
                                            have q196 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q195 rfl
                                            let q197 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q18) x (nat_lit 1) q22
                                            let q198 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q197
                                            have q199 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q25 q198
                                            have q200 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q21 q196 q199
                                            have q201 := @Cash.Proof.preR _ (Tropic.X.NF.setup q18) a _ _ _ 1 q194
                                            have q202 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q201 rfl
                                            let q203 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q18) a (nat_lit 1) q22
                                            let q204 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q203
                                            have q205 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q204 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q198 q25)
                                            have q206 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q202 q200 q205
                                            let q207 := Tropic.Op.sub q18 q14 q13
                                            let q208 := Tropic.Op.mul q18 q14 q207
                                            have q209 := Tropic.X.NF.mul _ q14 _ q208 _ _ _ rfl (Tropic.X.NF.atom q18 q14) q193 q206
                                            have q210 := Tropic.X.D.good _ true q14 false _ _ (@Tropic.X.NF.sub q18 q14 q41 _ q23 _ q23 (@Tropic.Op.subRow q18 q14 q41) (Tropic.X.NF.atom q18 q14) rfl q189) (Tropic.Op.maxY q18 q13 q41)
                                            have q211 := Tropic.X.D.donePos _ _ _ _ q210 (Tropic.X.NF.atom q18 q14)
                                            have q212 := Tropic.Step.prod_sign _ _ q207 q208 rfl _ false q211 (Tropic.Op.maxX q18 q13 q41)
                                            have q213 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q177
                                            have q214 := @Cash.Proof.preL _ (Tropic.X.NF.setup q18) q5 _ _ _ 1 q213
                                            have q215 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q214 rfl
                                            have q216 := @Cash.Proof.preL _ (Tropic.X.NF.setup q18) q7 _ _ _ 1 q213
                                            have q217 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q216 rfl
                                            let q218 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q5 (nat_lit 1) q177
                                            let q219 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q218
                                            let q220 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q7 (nat_lit 1) q177
                                            let q221 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q220
                                            have q222 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q219 q221
                                            have q223 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q215 q217 q222
                                            have q224 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q22
                                            have q225 := @Cash.Proof.preL _ (Tropic.X.NF.setup q18) q5 _ _ _ 1 q224
                                            have q226 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q225 rfl
                                            have q227 := @Cash.Proof.preL _ (Tropic.X.NF.setup q18) q7 _ _ _ 1 q224
                                            have q228 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q227 rfl
                                            let q229 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q5 (nat_lit 1) q22
                                            let q230 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q229
                                            let q231 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q7 (nat_lit 1) q22
                                            let q232 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q231
                                            have q233 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q230 q232
                                            have q234 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q226 q228 q233
                                            have q235 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q35
                                            have q236 := @Cash.Proof.preR (NSA.Obj.El q2) (Tropic.X.NF.setup q18) x q35 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q35 1 q235
                                            have q237 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q236 (@Eq.refl Bool true)
                                            have q238 := @Cash.Proof.preR _ (Tropic.X.NF.setup q18) x _ _ _ 1 q51
                                            have q239 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q238 rfl
                                            have q240 := @Cash.Proof.mulL (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q36 q37 q106 q130 q132 q140 q237 q239 q133
                                            let q241 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q232 q230
                                            have q242 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q241 q140
                                            have q243 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q234 q240 q242
                                            let q244 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q219 q221
                                            have q245 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q244 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q241 q140)
                                            have q246 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q223 q243 q245
                                            let q247 := Tropic.Op.mul q18 q8 q207
                                            have q248 := Tropic.X.NF.mul _ q8 _ q247 _ _ _ rfl q63 q193 q246
                                            have q251 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q231 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q252 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q229 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            let q253 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q231
                                            have q254 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q232 q230 q253 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q229) (@Cash.Proof.z (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q251 q252 q94
                                            have q255 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q129 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q256 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q131 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            let q257 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q129
                                            have q258 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q130 q132 q257 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q131) (@Cash.Proof.z (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q255 q256 q94
                                            have q259 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q254 q258 q94
                                            have q260 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q218 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q261 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q220 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            let q262 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q218
                                            have q263 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q219 q221 q262 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q220) (@Cash.Proof.z (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q260 q261 q94
                                            have q264 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q259 q263 q94
                                            let q265 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q253 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q229)
                                            have q266 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q198 q265
                                            let q267 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q257 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q131)
                                            have q268 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q25 q267
                                            let q269 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q265 q198
                                            let q270 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q25 q267
                                            have q271 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q269 q270
                                            have q272 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q266 q268 q271
                                            let q273 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q262 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q220)
                                            have q274 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q204 q273
                                            let q275 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q269 q270
                                            have q276 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q275 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q273 q204)
                                            have q277 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q272 q274 q276
                                            let q279 := Tropic.Op.sub q18 |b| b
                                            have q280 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.mul q18 q279 q5)
                                            let q281 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q18) b (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q18))
                                            have q282 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q281 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q283 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q101)
                                            have q284 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q282 q283
                                            have q285 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q18 (|b|) b) (Tropic.X.NF.atom q18 (|b|)) (Tropic.X.NF.atom q18 b) q284
                                            have q286 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q115 rfl
                                            have q287 := @Cash.Proof.preL _ (Tropic.X.NF.setup q18) b _ _ _ 1 q114
                                            have q288 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q287 (@Eq.refl Bool true)
                                            let q289 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q119
                                            let q290 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q18) b (nat_lit 1) q35
                                            let q291 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q290
                                            have q292 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q289 q291
                                            have q293 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q286 q288 q292
                                            have q294 := Tropic.X.NF.mul _ _ _ _ _ _ _ q280 q285 (Tropic.X.NF.atom q18 q5) q293
                                            let q295 := Tropic.Op.neg q18 b
                                            have q296 := Tropic.Step.prod_sign _ _ _ _ q280 false _ (Tropic.Op.maxX q18 b q295) q45
                                            have q297 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q290
                                            have q298 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q297 (@Eq.refl Bool true)
                                            have q299 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q119
                                            have q300 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q299 (@Eq.refl Bool true)
                                            let q301 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 1⟩) q290
                                            have q302 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q301 q120
                                            have q303 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q298 q300 q302
                                            have q304 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q28 false _ _ q294 q296) q303
                                            have q305 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q117 rfl
                                            let q306 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q121
                                            have q307 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q289 q306
                                            have q308 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q286 q305 q307
                                            have q309 := @Cash.Proof.preL _ (Tropic.X.NF.setup q18) b _ _ _ 1 q32
                                            have q310 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q309 rfl
                                            let q311 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q18) b (nat_lit 1) q31
                                            let q312 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q311
                                            have q313 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q291 q312
                                            have q314 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q288 q310 q313
                                            have q315 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q289 q306) (@Cash.Proof.node (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18) q312 q291)
                                            have q316 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q308 q314 q315
                                            have q317 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.mul q18 q279 q8)
                                            have q320 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q311 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q321 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q290 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            let q322 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q311
                                            let q323 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q290
                                            have q324 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q312 q291 q322 q323 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q320 q321 q94
                                            have q325 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q119 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q326 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q121 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            let q327 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q121
                                            have q328 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q289 q306 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q119) q327 (@Cash.Proof.z (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q325 q326 q94
                                            have q329 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q324 q328 q94
                                            have q330 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q290 (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) rfl
                                            let q331 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 1⟩) q290
                                            have q332 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q322 q331
                                            have q333 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q330 q332
                                            have q334 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q119 (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
                                            let q335 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 1⟩) q119
                                            have q336 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q335 q327
                                            have q337 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q334 q336
                                            let q338 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q322 q331
                                            let q339 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q335 q327
                                            have q340 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q338 q339
                                            have q341 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q333 q337 q340
                                            have q343 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q273 q338
                                            have q344 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q204 q339
                                            let q345 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q273 q338
                                            let q346 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q339 q204
                                            have q347 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q345 q346
                                            have q348 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q343 q344 q347
                                            have q349 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q275 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q345 q346)
                                            have q350 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q348 q349
                                            have q351 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q167
                                            have q352 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q167 q140 q267 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q167 q258 q351
                                            have q353 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q76 q167
                                            let q354 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q76 q167
                                            have q355 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q76 q170 q267 q167 q354 q352 q353
                                            have q356 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q25 q354
                                            have q357 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q355 q356
                                            let q358 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q25 q354
                                            have q359 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q269 q358
                                            have q360 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q357 q359
                                            have q361 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q119 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                            have q362 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q121 (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
                                            let q363 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 1⟩) q121
                                            have q364 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q363
                                            have q365 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q361 q362 q364
                                            have q366 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q363 q204
                                            have q367 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q365 q366
                                            let q368 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q363 q204
                                            have q369 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q345 q368
                                            have q370 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q367 q369
                                            have q371 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q269 q358) (@Cash.Proof.node (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18) q345 q368)
                                            have q372 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q360 q370 q371
                                            have q374 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q101
                                            have q375 := @Cash.Proof.preR _ (Tropic.X.NF.setup q18) x _ _ _ 1 q374
                                            have q376 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q375 rfl
                                            have q377 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q117 rfl
                                            let q378 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q18) x (nat_lit 1) q101
                                            let q379 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q378
                                            have q380 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q379 q327
                                            have q381 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q376 q377 q380
                                            have q382 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q281
                                            have q383 := @Cash.Proof.preR _ (Tropic.X.NF.setup q18) x _ _ _ 1 q382
                                            have q384 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q383 rfl
                                            have q385 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q309 rfl
                                            let q386 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q18) x (nat_lit 1) q281
                                            let q387 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q386
                                            have q388 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q387 q322
                                            have q389 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q384 q385 q388
                                            let q390 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q327 q379
                                            let q391 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q322 q387
                                            have q392 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q390 q391
                                            have q393 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q381 q389 q392
                                            have q394 := @Cash.Proof.preB _ (Tropic.X.NF.setup q18) (|b|) _ _ _ 1 1 q19
                                            have q395 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q394 rfl
                                            have q396 := @Cash.Proof.preL _ (Tropic.X.NF.setup q18) b _ _ _ 1 q102
                                            have q397 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q396 rfl
                                            let q398 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (|b|) (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q18))
                                            let q399 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q18) b (nat_lit 1) q101
                                            let q400 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 1⟩) q399
                                            have q401 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 1⟩) q398) q400
                                            have q402 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q395 q397 q401
                                            let q403 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 1⟩) q398) q400
                                            have q404 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q403 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q391 q390)
                                            have q405 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q402 q393 q404
                                            have q406 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.mul q18 q279 q157)
                                            have q409 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q311
                                            have q410 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q409 (@Eq.refl Bool true)
                                            have q411 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q386
                                            have q412 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q411 rfl
                                            let q413 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 1⟩) q311
                                            let q414 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 1⟩) q386
                                            have q415 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q413 q414
                                            have q416 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q410 q412 q415
                                            have q417 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q121
                                            have q418 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q417 (@Eq.refl Bool true)
                                            have q419 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q378
                                            have q420 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q419 rfl
                                            let q421 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 1⟩) q378
                                            have q422 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q122 q421
                                            have q423 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q418 q420 q422
                                            let q424 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q413 q414
                                            let q425 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q122 q421
                                            have q426 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q424 q425
                                            have q427 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q416 q423 q426
                                            have q428 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q398
                                            have q429 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (⟨0, 1, 3⟩) q428 rfl
                                            have q430 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q399
                                            have q431 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨1, 0, 3⟩) q430 rfl
                                            let q432 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 3⟩) q398
                                            let q433 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 3⟩) q399
                                            have q434 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q432 q433
                                            have q435 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q429 q431 q434
                                            let q436 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q432 q433
                                            have q437 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q436 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q424 q425)
                                            have q438 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q435 q427 q437
                                            have q439 := @Cash.Proof.preL _ (Tropic.X.NF.setup q18) (|b|) _ _ _ 1 q224
                                            have q440 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q439 rfl
                                            have q441 := @Cash.Proof.preL _ (Tropic.X.NF.setup q18) x _ _ _ 1 q224
                                            have q442 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q441 rfl
                                            have q443 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q227 rfl
                                            have q444 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q198 q253
                                            have q445 := @Cash.Proof.mulL (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q106 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q31) q23 q198 q253 (@Cash.Proof.node
                                              (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q253 q198) q442 q443 q444
                                            let q446 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (|b|) (nat_lit 1) q22
                                            let q447 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 1⟩) q446
                                            have q448 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q447 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q253 q198)
                                            have q449 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q440 q445 q448
                                            have q450 := Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q113 (Tropic.X.NF.atom q18 q14) q449
                                            have q451 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.mul q18 q157 q14)
                                            have q454 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q446 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                            have q455 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q231 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q456 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q197 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            let q457 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q197
                                            have q458 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q253 q198 q232 q457 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q455 q456 q94
                                            have q459 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q458 q454 q94
                                            let q460 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q232 q457
                                            have q461 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q432 q460
                                            let q462 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q432 q460
                                            have q463 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q462 q433
                                            have q464 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q461 q463
                                            let q465 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 1⟩) q446
                                            have q466 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q424 q465
                                            let q467 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q465 q424
                                            have q468 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q467 q425
                                            have q469 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q466 q468
                                            have q470 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q462 q433) (@Cash.Proof.node (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18) q467 q425)
                                            have q471 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q464 q469 q470
                                            have q473 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                            let q474 := b / 2
                                            let q475 := Tropic.Op.inv q18 2
                                            have q476 := Tropic.Op.flipMul q18 b q475 q474 (Tropic.Op.divRow q18 b 2)
                                            have q477 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q281
                                            have q478 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q477 rfl
                                            have q479 := Tropic.X.NF.scale q18 b q474 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q281) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18)
                                              (⟨1, 0, 1⟩) q281) 1 1 0 1 rfl (Tropic.Op.scaleMul _ _ _ _ _ _ q476 q100) (Tropic.X.NF.atom q18 b) q478
                                            have q480 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q281 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                            have q481 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q177)
                                            have q482 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q480 q481
                                            have q483 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q18 a q474) (Tropic.X.NF.atom q18 a) q479 q482
                                            let q484 := Tropic.Op.sub q18 a q474
                                            let q485 := Tropic.Op.mul q18 q14 q484
                                            have q486 := @Cash.Proof.preR _ (Tropic.X.NF.setup q18) b _ _ _ 1 q194
                                            have q487 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q486 rfl
                                            let q488 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q18) b (nat_lit 1) q22
                                            let q489 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 1⟩) q488
                                            have q490 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q204 q489
                                            have q491 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q202 q487 q490
                                            have q492 := Tropic.X.NF.mul _ q14 _ q485 _ _ _ (@Eq.refl (NSA.Obj.El q2) q485) (Tropic.X.NF.atom q18 q14) q483 q491
                                            have q493 := @Iff.mp _ (Tropic.Good q18 true true q484) (Tropic.Op.leSub q18 a q474) l
                                            have q494 := Tropic.Step.prod_sign _ _ _ q485 (@Eq.refl (NSA.Obj.El q2) q485) _ _ q211 q493
                                            have q495 := Tropic.X.D.good q18 true q28 true q485 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q489 q204) q492 q494
                                            have q496 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q488 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                            have q497 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q203 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            let q498 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q203
                                            have q499 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q489 q204 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 1⟩) q488) q498 (@Cash.Proof.z (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q496 q497 q94
                                            have q500 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q439 rfl
                                            let q501 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q446
                                            have q502 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q501 q379
                                            have q503 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q500 q376 q502
                                            have q504 := @Cash.Proof.preL _ (Tropic.X.NF.setup q18) b _ _ _ 1 q224
                                            have q505 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q504 rfl
                                            let q506 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q488
                                            have q507 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q506 q387
                                            have q508 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q505 q384 q507
                                            have q509 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q501 q387
                                            have q510 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q379 q506
                                            let q511 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q501 q387
                                            let q512 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q379 q506
                                            have q513 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q511 q512
                                            have q514 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q509 q510 q513
                                            have q515 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q503 q508 q514
                                            have q516 := @Cash.Proof.preL _ (Tropic.X.NF.setup q18) (|b|) _ _ _ 1 q213
                                            have q517 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q516 rfl
                                            have q518 := @Cash.Proof.preL _ (Tropic.X.NF.setup q18) b _ _ _ 1 q213
                                            have q519 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q518 rfl
                                            let q520 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (|b|) (nat_lit 1) q177
                                            let q521 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q520
                                            let q522 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q18) b (nat_lit 1) q177
                                            let q523 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q522
                                            have q524 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q521 q523
                                            have q525 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q517 q519 q524
                                            let q526 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q523 q521
                                            have q527 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q526 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q511 q512)
                                            have q528 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q525 q515 q527
                                            have q529 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.mul q18 q279 q207)
                                            have q530 := Tropic.Step.prod_sign _ _ _ _ q529 false false (Tropic.Op.maxX q18 b q295) (Tropic.Op.maxX q18 q13 q41)
                                            have q531 := Tropic.X.D.good _ _ q28 false _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q285 q193 q528) q530
                                            have q532 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q446
                                            have q533 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q532 (@Eq.refl Bool true)
                                            have q534 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q411 rfl
                                            let q535 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 1⟩) q386
                                            have q536 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q447 q535
                                            have q537 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q533 q534 q536
                                            have q538 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q419 rfl
                                            have q539 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q488
                                            have q540 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q539 (@Eq.refl Bool true)
                                            let q541 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 1⟩) q378
                                            have q542 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q541 q489
                                            have q543 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q538 q540 q542
                                            let q544 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q447 q535
                                            let q545 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q541 q489
                                            have q546 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q544 q545
                                            have q547 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q537 q543 q546
                                            have q548 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q522
                                            have q549 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q548 rfl
                                            have q550 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q520
                                            have q551 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q550 rfl
                                            let q552 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 1⟩) q522
                                            let q553 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 1⟩) q520
                                            have q554 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q552 q553
                                            have q555 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q549 q551 q554
                                            let q556 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q552 q553
                                            have q557 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q556 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q544 q545)
                                            have q558 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q555 q547 q557
                                            have q559 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q541 q498
                                            have q560 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q488 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                            have q561 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q541
                                            have q562 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q541 q489 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 1⟩) q488) (@Cash.Proof.z (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18)) q541 q560 q561
                                            have q563 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q562 q559
                                            let q564 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q541 q498
                                            have q565 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q544 q564
                                            have q566 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q563 q565
                                            have q567 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q556 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q544 q564)
                                            have q568 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q566 q567
                                            have q569 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q495 q499) (Tropic.X.D.scale _ _ _ _ _ _ _ _ q531 q558) q568
                                            have q570 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q446 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                            have q571 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q386 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                            have q572 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q413
                                            have q573 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q413 q414 q535 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q413 q571 q572
                                            have q574 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q413
                                            have q575 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q465 q424 q447 q535 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q413 q413 q570 q573 q574
                                            have q576 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q378 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                            have q577 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q122
                                            have q578 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q122 q421 q541 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q122 q576 q577
                                            have q579 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q122 q498
                                            let q580 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q122 q498
                                            have q581 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q541 q498 q425 q122 q580 q578 q579
                                            have q582 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q413 q580
                                            have q583 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q575 q581 q582
                                            have q584 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q433 q553
                                            have q585 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q432 q552
                                            let q586 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q552 q432
                                            have q587 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q586 q460
                                            have q588 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q585 q587
                                            let q589 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q586 q460
                                            let q590 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q433 q553
                                            have q591 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q589 q590
                                            have q592 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q588 q584 q591
                                            have q593 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q589 q590) (@Cash.Proof.node (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18) q413 q580)
                                            have q594 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q592 q583 q593
                                            have q595 := @Cash.Proof.preR _ (Tropic.X.NF.setup q18) b _ _ _ 1 q235
                                            have q596 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q595 (@Eq.refl Bool true)
                                            have q597 := @Cash.Proof.preR _ (Tropic.X.NF.setup q18) b _ _ _ 1 q51
                                            have q598 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q597 rfl
                                            have q599 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q301 q413
                                            let q600 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q413 q301
                                            have q601 := @Cash.Proof.mulL (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q36 q37 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 1⟩) q281) q301 q413 q600 q596 q598 q599
                                            have q602 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q244 q600
                                            have q603 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q223 q601 q602
                                            let q604 := Tropic.Op.mul q18 q8 q484
                                            have q605 := Tropic.X.NF.mul _ q8 _ q604 _ _ _ rfl q63 q483 q603
                                            let q607 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q244 q600
                                            have q609 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q607 q230
                                            have q610 := Tropic.X.D.good _ _ q28 false _ _ (@Tropic.X.NF.mul q18 q5 q14 _ q36 q23 q230 rfl (Tropic.X.NF.atom q18 q5) (Tropic.X.NF.atom q18 q14) q226)
                                              (@Tropic.Step.prod_sign q18 q5 q14 _ rfl _ _ q45 q211)
                                            have q611 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q394 rfl
                                            have q612 := @Cash.Proof.preR _ (Tropic.X.NF.setup q18) b _ _ _ 1 q374
                                            have q613 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q612 rfl
                                            let q614 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q398
                                            have q615 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q614 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q399)
                                            have q616 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q611 q613 q615
                                            have q617 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q396 rfl
                                            have q618 := @Cash.Proof.preB _ (Tropic.X.NF.setup q18) b _ _ _ 1 1 q19
                                            have q619 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q618 rfl
                                            let q620 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q18) b (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q18))
                                            let q621 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q620
                                            have q622 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q399) q621
                                            have q623 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q617 q619 q622
                                            have q624 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q614 q621
                                            have q625 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q399 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                            have q626 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q614 q621) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18)
                                              (⟨0, 2, 0⟩) q399)
                                            have q627 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q624 q625 q626
                                            have q628 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q616 q623 q627
                                            have q629 := Tropic.X.D.good _ true q28 false _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q285 q285 q628) (@Tropic.Step.square q18 q279 _ rfl)
                                            have q630 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 3⟩) (⟨0, 2, 0⟩) (⟨0, 1, 1⟩) q430 rfl
                                            have q631 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) q428 rfl
                                            have q632 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q620
                                            have q633 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) q632 rfl
                                            let q634 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 3⟩) q398
                                            have q635 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q634 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 3⟩) q620)
                                            have q636 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q631 q633 q635
                                            have q637 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q634 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18)
                                              (⟨1, 0, 3⟩) q620)) q400
                                            have q638 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q636 q630 q637
                                            have q639 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.mul q18 q279 q484)
                                            have q640 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q612 rfl
                                            have q641 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q521 q400
                                            have q642 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q177) (@Cash.Proof.leaf (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18) (⟨0, 1, 1⟩) q281) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q101) q521 q400 (@Cash.Proof.node (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18) q400 q521) q517 q640 q641
                                            have q643 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) q618 rfl
                                            have q644 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q523 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 1⟩) q620)
                                            have q645 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q177) (@Cash.Proof.leaf (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18) (⟨0, 1, 1⟩) q281) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q281) q523 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18)
                                              (⟨1, 0, 1⟩) q620) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q523 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 1⟩) q620)) q519 q643 q644
                                            have q646 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q400 q521) (@Cash.Proof.node (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18) q523 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 1⟩) q620))
                                            have q647 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q642 q645 q646
                                            have q648 := Tropic.X.NF.mul _ _ _ _ _ _ _ q639 q285 q483 q647
                                            have q649 := Tropic.Step.prod_sign _ _ _ _ q639 false _ (Tropic.Op.maxX q18 b q295) q493
                                            have q650 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q548 rfl
                                            have q651 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (⟨0, 1, 3⟩) q632 rfl
                                            let q652 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 1⟩) q522
                                            have q653 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q652 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 3⟩) q620)
                                            have q654 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q650 q651 q653
                                            have q655 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q550 rfl
                                            let q656 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 1⟩) q520
                                            have q657 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q433 q656
                                            have q658 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q431 q655 q657
                                            have q659 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q652 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18)
                                              (⟨0, 1, 3⟩) q620)) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q433 q656)
                                            have q660 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q654 q658 q659
                                            have q661 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q28 true _ _ q648 q649) q660
                                            have q662 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q634 q652
                                            have q663 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q620 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
                                            let q664 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q652 q634
                                            have q665 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q664
                                            have q666 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q662 q663 q665
                                            have q667 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q399 (⟨0, 1, 1⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
                                            let q668 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 3⟩) q399
                                            have q669 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q668 q656
                                            have q670 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q667 q669
                                            let q671 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q668 q656
                                            have q672 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q664 q671
                                            have q673 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q666 q670 q672
                                            have q674 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q629 q638) q661 q673
                                            have q675 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q230 q664
                                            let q676 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q664 q230
                                            have q677 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q676 q671
                                            have q678 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q675 q677
                                            have q679 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q676 q671) q607
                                            have q680 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q678 q679
                                            have q682 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q399 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
                                            have q683 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q520 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                            have q684 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q682 q683 q94
                                            have q685 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q522 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                            have q686 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q398 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
                                            have q687 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q685 q686 q94
                                            have q688 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q232 q230
                                            have q689 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q241 q457
                                            let q690 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q241 q457
                                            have q691 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q232 q457 q230 q241 q690 q688 q689
                                            have q692 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q690
                                            have q693 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q687 q691 q692
                                            have q694 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q690
                                            have q695 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q693 q684 q694
                                            have q696 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q311 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
                                            have q697 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q312 q301
                                            let q698 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q312 q301
                                            have q699 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q413 q301 q413 q312 q698 q696 q697
                                            have q700 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q244 q698
                                            have q701 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q699 q700
                                            let q702 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q244 q698
                                            have q703 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q702 q580
                                            have q704 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q701 q703
                                            have q705 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q690 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q702 q580)
                                            have q706 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q695 q704 q705
                                            have q708 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q229 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q709 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q253 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q229) q232 q230 (@Cash.Proof.z (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q455 q708 q94
                                            have q710 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q709 q456 q94
                                            have q711 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q358
                                            have q712 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q269 q358 q690 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q358 q710 q711
                                            have q713 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q311 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q714 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q290 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                            have q715 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q322 q331 q312 q301 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q713 q714 q94
                                            have q716 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q218 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q717 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q220 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q718 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q262 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q220) q219 q221 (@Cash.Proof.z (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q716 q717 q94
                                            have q719 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q718 q715 q94
                                            have q720 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q121 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                            have q721 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q363 q204 q122 q498 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q720 q497 q94
                                            have q722 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q345 q368 q702 q580 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q719 q721 q94
                                            have q723 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q358
                                            have q724 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q269 q358) (@Cash.Proof.node (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18) q345 q368) q690 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q702 q580) q358 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q358 q712 q722 q723
                                            have q725 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q38 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                            have q726 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q85 q57
                                            let q727 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨2, 0, 0⟩) q38
                                            let q728 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q85 q57
                                            have q729 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q727 q728
                                            have q730 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q725 q726 q729
                                            have q731 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q87 q59 q730
                                            let q732 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q727 q728
                                            have q733 := Tropic.X.NF.mul q18 q8 q8 q9 q62 q62 q732 (@Eq.refl (NSA.Obj.El q2) q9) q63 q63 q731
                                            have q734 := Tropic.X.NF.add q18 q12 q15 q16 q76 q25 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q25 q76) rfl q77 q26 q79
                                            have q735 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q736 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q732
                                            have q737 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q75 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q738 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q75) q732 q76 (@Cash.Proof.z (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18)) q732 q737 q736
                                            have q739 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q735 q738 q736
                                            have q740 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q18 q9 q16) q733 q734 q739
                                            have q741 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q742 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q75 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q743 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q38 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                            have q744 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q84 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q745 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q56 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q746 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q96 q137 q85 q57 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q744 q745 q94
                                            have q747 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q163 q164 q727 q728 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q743 q746 q94
                                            have q748 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q76 q167 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q75) q732 (@Cash.Proof.z (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q742 q747 q94
                                            have q749 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q25 q354 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q24) (@Cash.Proof.node (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q75) q732) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q741 q748 q94
                                            have q753 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q754 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q39 q57 q95 q137 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q50 q753 q94
                                            have q756 := Tropic.X.NF.mul _ q5 q5 q69 _ _ _ rfl (Tropic.X.NF.atom q18 q5) (Tropic.X.NF.atom q18 q5) q83
                                            have q758 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q137 q96
                                            have q759 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q95 q164
                                            have q760 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q95 q137 q96 q164 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q95 q164) q758 q759
                                            have q761 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q161 q165
                                            have q763 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q353 q356
                                            have q773 := Tropic.X.D.good _ true q5 false _ _ q285 (Tropic.Op.maxX q18 b q295)
                                            have q774 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) q102 rfl
                                            have q775 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 3⟩) (⟨0, 1, 0⟩) (⟨0, 1, 3⟩) q477 rfl
                                            let q776 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 3⟩) q101
                                            have q777 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q776 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 3⟩) q281)
                                            have q778 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q774 q775 q777
                                            let q779 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q18) x (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18)))
                                            have q780 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q779 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q776 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18)
                                              (⟨0, 1, 3⟩) q281))
                                            have q782 := Tropic.X.NF.sub _ q41 _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) _ _ (Tropic.Op.negRow q18 b) rfl (Tropic.X.NF.atom q18 b) q282
                                            have q783 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q281 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q784 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q783 q283
                                            have q785 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q18 (|b|) q295) (Tropic.X.NF.atom q18 (|b|)) q782 q784
                                            have q786 := Tropic.X.D.good _ true q5 false _ _ q785 (Tropic.Op.maxY q18 b q295)
                                            have q787 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) q477 rfl
                                            let q788 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 3⟩) q281
                                            have q789 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q776 q788
                                            have q790 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q774 q787 q789
                                            have q791 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q101 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                            have q792 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q106
                                            have q793 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q791 q792
                                            have q794 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q18 x q3) (Tropic.X.NF.atom q18 x) q105 q793
                                            have q795 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q101 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                            have q796 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q36
                                            have q797 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q183 q796
                                            have q798 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q795 q797 q796
                                            have q799 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q18 q5 q4) (Tropic.X.NF.atom q18 q5) q794 q798
                                            have q801 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q802 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            let q808 := Tropic.Op.sub q18 q5 q4
                                            have q810 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q183 q802 q94
                                            have q811 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q795 q810 q94
                                            have q813 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q101 (⟨1, 0, 3⟩) (⟨0, 1, 1⟩) (⟨0, 1, 3⟩) rfl
                                            have q814 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 3⟩) q101) q788
                                            have q815 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q813 q814
                                            let q816 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q35
                                            have q817 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18)
                                              (⟨0, 1, 3⟩) q101) q788) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q106 q816)
                                            have q818 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q815 q817
                                            have q820 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q101 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
                                            have q821 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q281 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
                                            have q822 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q820 q821 q94
                                            have q823 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q816
                                            have q824 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q106 q816 q779 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q816 q183 q823
                                            have q825 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q776 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18)
                                              (⟨0, 1, 3⟩) q281)) q779 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 3⟩) q101) q788) (@Cash.Proof.node
                                              (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q106 q816) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q816 q816 q822 q824 q823
                                            have q830 := Tropic.X.D.good q18 true x true q7 q37 (Tropic.X.NF.atom q18 q7) q48
                                            have q831 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q832 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q188 q46 q94
                                            have q833 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q795 q832 q94
                                            have q835 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 1⟩) q101) q779
                                            have q836 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q779
                                            have q837 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q46 q836
                                            have q838 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q837 q835
                                            have q840 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q779
                                            have q841 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q795 q840
                                            have q842 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q101 (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (⟨1, 0, 1⟩) rfl
                                            have q843 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q104
                                            have q844 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q842 q821 q843
                                            have q845 := Tropic.X.D.good _ true x false _ _ q285 (Tropic.Op.maxX q18 b q295)
                                            have q846 := Tropic.X.D.good _ true x false _ _ q785 (Tropic.Op.maxY q18 b q295)
                                            have q847 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q845 q778) (Tropic.X.D.scale _ _ _ _ _ _ _ _ q846 q790) q844
                                            have q862 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q163 q137
                                            have q863 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q95 q137 q95 q163 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q163 q137) q161 q862
                                            have q865 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q25 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q163 q137)
                                            let q866 := Tropic.Op.mul q18 q5 q808
                                            have q867 := @Cash.Proof.preR _ (Tropic.X.NF.setup q18) (|b|) _ _ _ 1 q235
                                            have q868 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q867 (@Eq.refl Bool true)
                                            have q869 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q236 rfl
                                            have q870 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q257 q85
                                            have q871 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q779 q36 q36 q257 q85 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q85 q257) q869 q83 q870
                                            have q872 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q120 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q85 q257)
                                            have q873 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q868 q871 q872
                                            have q874 := Tropic.X.NF.mul _ q5 _ q866 _ _ _ (@Eq.refl (NSA.Obj.El q2) q866) (Tropic.X.NF.atom q18 q5) q799 q873
                                            have q877 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q129 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q878 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q85 q257 q96 q130 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q93 q877 q94
                                            let q879 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q96 q130
                                            have q880 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q85 q257) q120 q879 q335 (@Cash.Proof.z (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q878 q361 q94
                                            have q881 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q106 q180
                                            let q882 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q180 q106
                                            have q883 := Tropic.X.NF.add q18 x (-a) (x + -a) q106 q180 q882 rfl (Tropic.X.NF.atom q18 x) q179 q881
                                            have q884 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q882
                                            have q885 := Tropic.X.NF.sub q18 (x + -a) q41 q10 q882 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q882 (Tropic.Op.subRow q18 (x + -a) q41) q883 (@Eq.refl (NSA.Obj.El q2) q41) q884
                                            have q886 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q74
                                            have q887 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q183 q886
                                            have q888 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q74
                                            have q889 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q187 q887 q888
                                            have q890 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q18 q11 q10) (Tropic.X.NF.atom q18 q11) q885 q889
                                            have q891 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q73
                                            have q892 := @Cash.Proof.preR (NSA.Obj.El q2) (Tropic.X.NF.setup q18) x q73 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q73 1 q891
                                            have q893 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q892 (@Eq.refl Bool true)
                                            let q894 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q18) x (nat_lit 1) q73
                                            let q895 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q894
                                            have q896 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q76 q895
                                            have q897 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q72 q893 q896
                                            have q898 := @Cash.Proof.preR _ (Tropic.X.NF.setup q18) a _ _ _ 1 q891
                                            have q899 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q898 (@Eq.refl Bool true)
                                            let q900 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q18) a (nat_lit 1) q73
                                            let q901 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q900
                                            have q902 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q901 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q895 q76)
                                            have q903 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q899 q897 q902
                                            let q904 := Tropic.Op.sub q18 q11 q10
                                            let q905 := Tropic.Op.mul q18 q11 q904
                                            have q906 := Tropic.X.NF.mul _ q11 _ q905 _ _ _ rfl (Tropic.X.NF.atom q18 q11) q890 q903
                                            have q907 := Tropic.X.D.good _ true q11 false _ _ (@Tropic.X.NF.sub q18 q11 q41 _ q74 _ q74 (@Tropic.Op.subRow q18 q11 q41) (Tropic.X.NF.atom q18 q11) (@Eq.refl (NSA.Obj.El q2) q41) q886)
                                              (Tropic.Op.maxY q18 q10 q41)
                                            have q908 := Tropic.X.D.donePos _ _ _ _ q907 (Tropic.X.NF.atom q18 q11)
                                            have q909 := Tropic.Step.prod_sign _ _ q904 q905 rfl _ false q908 (Tropic.Op.maxX q18 q10 q41)
                                            have q910 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q335 q901
                                            have q911 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q879 q76
                                            let q912 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q76 q879
                                            have q913 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q895 q912
                                            have q914 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q911 q913
                                            have q915 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q895 q912) (@Cash.Proof.node (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18) q901 q335)
                                            have q916 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q914 q910 q915
                                            have q918 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q73
                                            have q919 := @Cash.Proof.preL (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q5 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q73 q73 1 q918
                                            have q920 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q919 (@Eq.refl Bool true)
                                            let q921 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q5 (nat_lit 1) q73
                                            let q922 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q921
                                            have q923 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q922 q257
                                            have q924 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q920 q869 q923
                                            let q925 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q922 q257
                                            have q926 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q219 q925
                                            have q927 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q215 q924 q926
                                            let q928 := Tropic.Op.mul q18 q5 q904
                                            have q929 := Tropic.X.NF.mul _ q5 _ q928 _ _ _ rfl (Tropic.X.NF.atom q18 q5) q890 q927
                                            have q930 := Tropic.Step.prod_sign _ _ q904 q928 rfl _ false q45 (Tropic.Op.maxX q18 q10 q41)
                                            have q931 := Tropic.X.D.good q18 true q28 false q928 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q925 q219) q929 q930
                                            have q932 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q219 q291
                                            let q933 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q219 q291
                                            have q934 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q933 q289
                                            have q935 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q932 q934
                                            have q936 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q925 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q933 q289)
                                            have q937 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q935 q936
                                            have q938 := Tropic.X.D.plus _ _ _ _ _ _ q931 (Tropic.X.D.good _ _ q28 false _ _ q294 q296) q937
                                            have q939 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q895 q922
                                            have q940 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q96
                                            have q941 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q96 q130 q257 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q96 q255 q940
                                            have q942 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q76 q96
                                            let q943 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q76 q96
                                            have q944 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q76 q879 q257 q96 q943 q941 q942
                                            let q945 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q922 q895
                                            have q946 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q945 q943
                                            have q947 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q939 q944 q946
                                            have q948 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q119 (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) rfl
                                            have q949 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q901 q291
                                            let q950 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q901 q291
                                            have q951 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q219 q950
                                            have q952 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q949 q951
                                            let q953 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q219 q950
                                            have q954 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q953 q120
                                            have q955 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q952 q948 q954
                                            let q956 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q953 q120
                                            have q957 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q945 q943) q956
                                            have q958 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q947 q955 q957
                                            have q959 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q25 q945
                                            have q960 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q758 q165
                                            have q961 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q76 q96 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q163 q137) q167 q354 q960 q353
                                            let q962 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q25 q945
                                            have q963 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q962 q354
                                            have q964 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q959 q961 q963
                                            have q965 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q962 q354) q956
                                            have q966 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q964 q965
                                            have q968 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q375 rfl
                                            let q969 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q378
                                            have q970 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q969 q289
                                            have q971 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q968 q286 q970
                                            have q972 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q383 rfl
                                            let q973 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q386
                                            have q974 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q973 q291
                                            have q975 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q972 q288 q974
                                            let q976 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q289 q969
                                            let q977 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q291 q973
                                            have q978 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q976 q977
                                            have q979 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q971 q975 q978
                                            have q980 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q403 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q977 q976)
                                            have q981 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q402 q979 q980
                                            have q982 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.mul q18 q279 q808)
                                            have q985 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q297 rfl
                                            have q986 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q411 rfl
                                            have q987 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q331 q535
                                            let q988 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q331 q535
                                            have q989 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q291 q973 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 1⟩) (@Cash.Proof.eps (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18))) q331 q535 q988 q985 q986 q987
                                            have q990 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q299 rfl
                                            have q991 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q419 rfl
                                            have q992 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q335 q541
                                            let q993 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q335 q541
                                            have q994 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q289 q969 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 1⟩) (@Cash.Proof.eps (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18))) q335 q541 q993 q990 q991 q992
                                            have q995 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q988 q993
                                            have q996 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q989 q994 q995
                                            have q997 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q436 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q988 q993)
                                            have q998 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q435 q996 q997
                                            have q999 := @Cash.Proof.preL _ (Tropic.X.NF.setup q18) x _ _ _ 1 q918
                                            have q1000 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q999 (@Eq.refl Bool true)
                                            have q1001 := @Cash.Proof.mulL (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q779 q36 q74 q895 q922 q945 q1000 q920 q939
                                            have q1002 := @Cash.Proof.preL _ (Tropic.X.NF.setup q18) (|b|) _ _ _ 1 q918
                                            have q1003 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q1002 (@Eq.refl Bool true)
                                            let q1004 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (|b|) (nat_lit 1) q73
                                            let q1005 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 1⟩) q1004
                                            have q1006 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q1005 q945
                                            have q1007 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q1003 q1001 q1006
                                            have q1008 := Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q799 (Tropic.X.NF.atom q18 q11) q1007
                                            have q1010 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q1004 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                            have q1011 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q921 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q1012 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q894 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q1013 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q922 q895 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q921) (@Cash.Proof.leaf (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q894) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18)) q1011 q1012 q94
                                            have q1014 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q1013 q1010 q94
                                            let q1016 := Tropic.Op.mul q18 q11 q484
                                            have q1017 := @Cash.Proof.preR _ (Tropic.X.NF.setup q18) b _ _ _ 1 q891
                                            have q1018 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q1017 (@Eq.refl Bool true)
                                            let q1019 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q18) b (nat_lit 1) q73
                                            let q1020 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 1⟩) q1019
                                            have q1021 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q901 q1020
                                            have q1022 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q899 q1018 q1021
                                            have q1023 := Tropic.X.NF.mul _ q11 _ q1016 _ _ _ (@Eq.refl (NSA.Obj.El q2) q1016) (Tropic.X.NF.atom q18 q11) q483 q1022
                                            have q1024 := Tropic.Step.prod_sign _ _ _ q1016 rfl _ _ q908 q493
                                            have q1025 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q1019 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                            have q1026 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q900 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            let q1027 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 1⟩) q1019
                                            let q1028 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q900
                                            have q1029 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q1020 q901 q1027 q1028 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q1025 q1026 q94
                                            have q1030 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q28 true _ _ q1023 q1024) q1029
                                            let q1031 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 1⟩) q1004
                                            let q1032 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q1027 q1028
                                            have q1033 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q1031 q1032
                                            let q1034 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q921) (@Cash.Proof.leaf (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q894)
                                            have q1035 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q1034 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q1032 q1031)
                                            have q1036 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q1033 q1035
                                            have q1037 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q433 q1034
                                            let q1038 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q433 q1034
                                            have q1039 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q432 q1038
                                            have q1040 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q1037 q1039
                                            have q1041 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q993 q1031
                                            have q1042 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q988 q1028
                                            let q1043 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q1028 q988
                                            have q1044 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q1027 q1043
                                            have q1045 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q1042 q1044
                                            let q1046 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q1027 q1043
                                            let q1047 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q993 q1031
                                            have q1048 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q1046 q1047
                                            have q1049 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q1045 q1041 q1048
                                            have q1050 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q432 q1038) (@Cash.Proof.node (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18) q1046 q1047)
                                            have q1051 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q1040 q1049 q1050
                                            have q1053 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1002 rfl
                                            let q1054 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q1004
                                            have q1055 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q1054 q969
                                            have q1056 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q1053 q968 q1055
                                            have q1057 := @Cash.Proof.preL _ (Tropic.X.NF.setup q18) b _ _ _ 1 q918
                                            have q1058 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q1057 (@Eq.refl Bool true)
                                            let q1059 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q1019
                                            have q1060 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q1059 q973
                                            have q1061 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q1058 q972 q1060
                                            let q1062 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q969 q1054
                                            let q1063 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q1059 q973
                                            have q1064 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q1062 q1063
                                            have q1065 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q1056 q1061 q1064
                                            have q1066 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q526 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q1063 q1062)
                                            have q1067 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q525 q1065 q1066
                                            have q1068 := Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q285 q890 q1067
                                            have q1069 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.mul q18 q279 q904)
                                            have q1070 := Tropic.Step.prod_sign _ _ _ _ q1069 false false (Tropic.Op.maxX q18 b q295) (Tropic.Op.maxX q18 q10 q41)
                                            have q1071 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q1019
                                            have q1072 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q1071 (@Eq.refl Bool true)
                                            have q1073 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q411 rfl
                                            have q1074 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q1020 q414
                                            let q1075 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q1020 q414
                                            have q1076 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q1059 q973 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 1⟩) (@Cash.Proof.eps (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18))) q1020 q414 q1075 q1072 q1073 q1074
                                            have q1077 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q419 rfl
                                            have q1078 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q1004
                                            have q1079 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q1078 (@Eq.refl Bool true)
                                            have q1080 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q421 q1005
                                            let q1081 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q421 q1005
                                            have q1082 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q969 q1054 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 1⟩) (@Cash.Proof.eps (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18))) q421 q1005 q1081 q1077 q1079 q1080
                                            have q1083 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q1075 q1081
                                            have q1084 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q1076 q1082 q1083
                                            have q1085 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q556 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q1075 q1081)
                                            have q1086 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q555 q1084 q1085
                                            have q1087 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q28 false _ _ q1068 q1070) q1086
                                            let q1088 := Tropic.Op.mul q18 q5 q484
                                            have q1089 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q219 q301
                                            have q1090 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q177) (@Cash.Proof.leaf (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18) (⟨0, 1, 1⟩) q281) q36 q219 q301 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q219 q301) q215 q596 q1089
                                            have q1091 := Tropic.X.NF.mul _ q5 _ q1088 _ _ _ (@Eq.refl (NSA.Obj.El q2) q1088) (Tropic.X.NF.atom q18 q5) q483 q1090
                                            have q1092 := Tropic.Step.prod_sign _ _ _ q1088 rfl _ _ q45 q493
                                            have q1093 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q290 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                            have q1094 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q219 q301 q262 q331 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q260 q1093 q94
                                            have q1095 := Tropic.X.D.negate q18 true q28 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q219 q301) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q262 q331)
                                              (Tropic.X.D.good _ _ q28 true _ _ q1091 q1092) q1094
                                            have q1096 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q1020 q262
                                            have q1097 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q414 q331
                                            let q1098 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q1020 q262
                                            let q1099 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q331 q414
                                            have q1100 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q1098 q1099
                                            have q1101 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q1096 q1097 q1100
                                            let q1102 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q1098 q1099
                                            have q1103 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q1102 q1081
                                            have q1104 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q1101 q1103
                                            let q1105 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q1102 q1081
                                            have q1106 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q556 q1105
                                            have q1107 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q1104 q1106
                                            have q1108 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q634
                                            have q1109 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q685 q1108
                                            have q1110 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q668
                                            have q1111 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q668 q656 q553 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q668 q683 q1110
                                            have q1112 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q634 q668
                                            have q1113 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q552 q553 q664 q671 q634 q668 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q634 q668) q1109 q1111 q1112
                                            have q1114 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q634 q668) q1105
                                            have q1115 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q1113 q1114
                                            have q1116 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q1087 q1095 q1107) q674 q1115
                                            have q1117 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q1034
                                            have q1118 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q433 q1034 q668 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q1034 q682 q1117
                                            have q1119 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q432 q1038 q634 q668 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q1034 q1034 q686 q1118 q1117
                                            have q1120 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q1019 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                            have q1121 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q262
                                            have q1122 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q1020 q262 q1027 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q262 q1120 q1121
                                            have q1123 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q290 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
                                            have q1124 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q386 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                            have q1125 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q323
                                            have q1126 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q331 q535 q331 q414 q323 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q323 q1123 q1124 q1125
                                            have q1127 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q1028 q323
                                            let q1128 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q1028 q323
                                            have q1129 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q1028 q988 q1099 q323 q1128 q1126 q1127
                                            have q1130 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q262 q1128
                                            have q1131 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q1122 q1129 q1130
                                            have q1132 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q378 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                            have q1133 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q335
                                            have q1134 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q335 q541 q421 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q335 q1132 q1133
                                            have q1135 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q1004 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                            have q1136 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q993 q1031 q421 q1005 q335 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q335 q1134 q1135 q1133
                                            let q1137 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q262 q1128
                                            have q1138 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q1137 q335
                                            have q1139 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q1131 q1136 q1138
                                            have q1140 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q1034 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q1137 q335)
                                            have q1141 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q1119 q1139 q1140
                                            have q1142 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q25
                                            have q1143 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q1013 q1142
                                            have q1144 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q962 q354 q1034 q25 q358 q1143 q356
                                            have q1145 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q1026 q321 q94
                                            have q1146 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q219 q950 q262 q1128 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q260 q1145 q94
                                            have q1147 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q953 q120 q1137 q335 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q1146 q361 q94
                                            have q1148 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q962 q354) q956 q1034 (@Cash.Proof.node (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18) q1137 q335) q358 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q18)) q358 q1144 q1147 q723
                                            have q1151 := fun (q1 : ¬q9 ≤ q16) => have q151 := (fun (q149 : Tropic.Good q18 false false q28) => have q150 := (@Iff.mpr _ (Tropic.Good q18 true true q28) (Tropic.Op.leSub q18 q9 q16)
                                              (Tropic.Step.of_zero _ _ true q149) :); (q1 q150 :) :); have q752 := (fun (q80 : Tropic.Promo q18 true q28 q60) => have q91 := (fun (q89 : Tropic.Good q18 true false q8) =>
                                              Tropic.Step.promo_sign _ _ _ _ q80 (Tropic.Step.prod_sign _ _ _ q60 rfl _ _ q48 q89) :); have q92 := (Tropic.Step.prod_sign _ _ q8 q81 rfl _ true q45 (Tropic.Step.sign_cover _ _ q91) :);
                                              have q98 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q28 true _ _ q88 q92) q97 :); have q156 := (fun (q147 : Tropic.Good q18 false false q148) =>
                                              have q152 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q18 _ q7 _ q148 _ (@Tropic.X.NF.sub q18 q41 q7 q148 _ q37 _ (@Tropic.Op.subRow q18 q41 q7) rfl (Tropic.X.NF.atom q18 q7) q46)
                                              (@Tropic.Step.of_zero q18 q148 _ q147)) q46 :); have q153 := (Tropic.X.D.donePos _ _ _ _ q152 (Tropic.X.NF.atom q18 q7) :); have q154 := (Tropic.Step.prod_left q18 q7 q8 q60 rfl
                                              (Tropic.Step.sign_zero _ _ q153 q48) :); (Tropic.Step.cmp_link _ q68 _ _ (Tropic.Step.promo_cmp _ _ _ _ q80) q151 q154 :) :); have q159 := (Tropic.Step.prod_left _ _ _ _ q158
                                              (Tropic.Op.minComp _ _ _ q156) :); have q160 := (Tropic.X.D.good _ _ q28 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q113 q63 q146) (Tropic.Step.of_zero _ _ false q159) :);
                                              have q176 := (Tropic.X.D.plus _ _ _ _ _ _ q78 (Tropic.X.D.plus _ _ _ _ _ _ q98 q160 q172) q175 :); have q249 := (Tropic.Step.prod_sign q18 q8 q207 q247 rfl true false
                                              (Tropic.Step.sign_cover _ _ q91) (Tropic.Op.maxX q18 q13 q41) :); have q250 := (Tropic.X.D.good q18 true q28 true q247 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (@Cash.Proof.node
                                              (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q241 q140) q244) q248 q249 :); have q278 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q28 false _ _ q209 q212)
                                              (Tropic.X.D.negate _ _ _ _ _ q250 q264) q277 :); have q318 := (Tropic.Step.prod_sign _ _ _ _ q317 false true (Tropic.Op.maxX q18 b q295) (Tropic.Step.sign_cover _ _ q91) :);
                                              have q319 := (Tropic.X.D.good _ _ q28 true _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q285 q63 q316) q318 :); have q342 := (Tropic.X.D.plus _ _ _ _ _ _ q304
                                              (Tropic.X.D.negate _ _ _ _ _ q319 q329) q341 :); have q373 := (Tropic.X.D.plus _ _ _ _ _ _ q176 (Tropic.X.D.plus _ _ _ _ _ _ q278 q342 q350) q372 :);
                                              have q407 := (Tropic.Step.prod_right _ _ _ _ q406 (Tropic.Op.minComp _ _ _ q156) :); have q408 := (Tropic.X.D.good _ _ q28 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q285 q113 q405)
                                              (Tropic.Step.of_zero _ _ true q407) :); have q452 := (Tropic.Step.prod_left _ _ _ _ q451 (Tropic.Op.minComp _ _ _ q156) :); have q453 := (Tropic.X.D.good _ _ q28 _ _ _ q450
                                              (Tropic.Step.of_zero _ _ true q452) :); have q472 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q408 q438) (Tropic.X.D.negate _ _ _ _ _ q453 q459) q471 :);
                                              have q606 := (Tropic.Step.prod_sign _ q8 _ q604 rfl true _ (Tropic.Step.sign_cover _ _ q91) q493 :); have q608 := (Tropic.X.D.good q18 true q28 false q604 q607 q605 q606 :);
                                              have q681 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q608 q610 q609) q674 q680 :); have q707 := (Tropic.X.D.plus _ _ _ _ _ _
                                              (Tropic.X.D.plus _ _ _ _ _ _ q472 q569 q594) q681 q706 :); have q750 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q373 q707 q724) q740 q749 :); have q751 := (@Iff.mpr _
                                              (Tropic.Good q18 true true q28) (Tropic.Op.leSub q18 q9 q16) q750 :); (q1 q751 :) :); have q755 := (Tropic.X.D.negate q18 true q28 (@Cash.Proof.node (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18) q39 q57) q141 (Tropic.X.D.lack _ _ _ _ _ q64 q752) q754 :); have q766 := (fun (q67 : ¬Tropic.Cmp q18 q68 q28 q69) => have q757 := (Tropic.X.D.negate _ _ _ _ _
                                              (Tropic.X.D.small _ true _ true _ _ q756 q67) q93 :); have q762 := (Tropic.X.D.plus q18 true q28 q95 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q95 q164) q167
                                              (Tropic.X.D.negate _ _ _ _ _ q49 q50) (Tropic.X.D.plus _ _ _ _ _ _ q755 q757 q760) q761 :); have q764 := (Tropic.X.D.plus q18 true q28 (@Cash.Proof.node (NSA.Obj.El q2)
                                              (Tropic.X.NF.setup q18) q25 q76) q167 q358 (Tropic.X.D.plus _ _ _ _ _ _ q78 q29 q79) q762 q763 :); have q765 := (@Iff.mpr _ (Tropic.Good q18 true true q28) (Tropic.Op.leSub q18 q9 q16)
                                              (Tropic.X.D.doneNeg _ _ _ _ _ q764 q740 q749) :); (q1 q765 :) :); have q768 := (fun (q66 : Tropic.Good q18 false false q5) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q766) q151
                                              (Tropic.Step.prod_left q18 q5 q5 q69 rfl q66) :); have q807 := (fun (q800 : Tropic.Good q18 false false (Tropic.Op.sub q18 q5 q41)) => have q803 := (Tropic.X.D.good _ _ q5 _ _ _ q43
                                              (Tropic.Step.of_zero _ _ true q800) :); have q804 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q803 q802) (Tropic.X.NF.atom q18 q5) q801 :);
                                              have q805 := (Tropic.Step.prod_left q18 q5 q5 q69 rfl (Tropic.Step.sign_zero _ _ q45 q804) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q766) q151 q805 :) :);
                                              have q809 := (Tropic.Step.of_zero _ q808 true (Tropic.Op.maxComp q18 q41 q4 q807) :); have q812 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q5 _ _ _ q799 q809) q811 :);
                                              have q819 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q786 q790) q812 q818 :); have q829 := (fun (q771 : ¬Tropic.Promo q18 true q5 x) =>
                                              have q772 := (Tropic.X.D.lack q18 q5 true x q106 (Tropic.X.NF.atom q18 x) q771 :); have q781 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q772 q188)
                                              (Tropic.X.D.scale _ _ _ _ _ _ _ _ q773 q778) q780 :); have q826 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q781 q819 q825) (Tropic.X.NF.atom q18 q5) q801 :);
                                              have q827 := (Tropic.Step.prod_left q18 q5 q5 q69 rfl (Tropic.Step.sign_zero _ _ q45 q826) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q766) q151 q827 :) :); have q850 := (fun
                                              (q770 : ¬Tropic.Cmp q18 q68 x q157) => have q834 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q113 q770) q833 :); have q839 := (Tropic.X.D.plus _ _ _ _ _ _
                                              (Tropic.X.D.negate _ _ _ _ _ q830 q831) q834 q838 :); have q848 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q847 q839 q841) (Tropic.X.NF.atom q18 x) q183 :);
                                              (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q829) q848 :) :); have q851 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q829) :); have q853 := (fun
                                              (q769 : ¬Tropic.Good q18 false false q148) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q850) (Tropic.Step.cmp_link _ q68 _ _ q851 q768) (Tropic.Op.minComp _ _ _ q769) :);
                                              have q854 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q853) :); have q855 := (Tropic.X.D.good _ _ q7 _ _ _ (@Tropic.X.NF.sub q18 q41 q7 q148 _ q37 _
                                              (@Tropic.Op.subRow q18 q41 q7) rfl (Tropic.X.NF.atom q18 q7) q46) q854 :); have q856 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q855 q46) (Tropic.X.NF.atom q18 q7) :);
                                              have q857 := (Tropic.Step.sign_zero _ _ (Tropic.Step.prod_sign _ _ _ q30 rfl _ _ q45 q856) (Tropic.Step.prod_sign _ _ _ q30 rfl _ _ q45 q48) :); have q859 := (fun
                                              (q65 : ¬Tropic.Good q18 false false q7) => Tropic.Step.prod_nz q18 q5 q7 q30 (@Eq.refl (NSA.Obj.El q2) q30) q768 q65 q857 :); have q860 := (Tropic.Step.prod_left q18 q7 q8 q60 rfl
                                              (Classical.byContradiction q859) :); have q861 := (Tropic.X.D.good _ _ q28 _ _ _ q64 (Tropic.Step.of_zero _ _ true q860) :); have q864 := (Tropic.X.D.plus _ _ _ _ _ _
                                              (Tropic.X.D.negate _ _ _ _ _ q49 q50) (Tropic.X.D.negate _ _ _ _ _ q861 q754) q863 :); have q875 := (Tropic.Step.prod_right _ q5 q808 q866 rfl (Tropic.Op.maxComp q18 q41 q4 q807) :);
                                              have q876 := (Tropic.X.D.good q18 true q28 true q866 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q18) q85 q257) q120) q874
                                              (Tropic.Step.of_zero _ _ true q875) :); have q917 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q876 q880) (Tropic.X.D.good _ _ q28 false _ _ q906 q909) q916 :);
                                              have q967 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q29 q864 q865) (Tropic.X.D.plus _ _ _ _ _ _ q917 q938 q958) q966 :); have q983 := (Tropic.Step.prod_right _ _ _ _ q982
                                              (Tropic.Op.maxComp q18 q41 q4 q807) :); have q984 := (Tropic.X.D.good _ _ q28 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q285 q799 q981) (Tropic.Step.of_zero _ _ true q983) :);
                                              have q1009 := (Tropic.Step.of_zero _ _ true (@Tropic.Step.prod_left q18 q808 q11 _ rfl (Tropic.Op.maxComp q18 q41 q4 q807)) :); have q1015 := (Tropic.X.D.negate _ _ _ _ _
                                              (Tropic.X.D.good _ _ q28 _ _ _ q1008 q1009) q1014 :); have q1052 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q984 q998)
                                              (Tropic.X.D.plus _ _ _ _ _ _ q1015 q1030 q1036) q1051 :); have q1149 := (Tropic.X.D.plus _ _ _ _ _ _ q967 (Tropic.X.D.plus _ _ _ _ _ _ q1052 q1116 q1141) q1148 :); have q1150 := (@Iff.mpr _
                                              (Tropic.Good q18 true true q28) (Tropic.Op.leSub q18 q9 q16) (Tropic.X.D.doneNeg _ _ _ _ _ q1149 q740 q749) :); (q1 q1150 :)
                                            exact Classical.byContradiction q1151)
  have g : burn (z.cast {u}) b =ₐ[nGoal G] burn (d.Y {u} plus) b :=
    ((z.near base {u}).bend (peel_soft b)).energy ((z.cast_mild {u}).bend (peel_soft b))
  have e : _ := h.trans (z.bounce_smoke _ _)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
   have q3 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q2
   have q4 := @instHFiniteProdObj _ _ qi2 q3
   have q5 := @testable_prod _ _ instTestableLevel instTestableJog
   have q6 := @testable_prod _ _ qi3 (@testable_prod _ _ instTestableThrow q5)
   have q7 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
   have q8 := @instNonemptyElProdObj _ _ instNonemptyElThrow q7
   have q9 := @instNonemptyElProdObj _ _ qi4 q8
   let q10 := burn (Deck.Y d {u} plus) b
   let q11 := smoke (X z {u}) a
   have q13 := @Scale.instIsStrictOrderedRingR G
   let q14 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q13 }
   let q15 := q10 - q11
   let q16 := max q15 0
   let q17 := Tropic.Step.zero q14
   let q18 := Tropic.Op.sub q14 q16 q17
   let q19 := burn (cast z {u}) b
   let q20 := q19 - q10
   let q21 := Tropic.Step.one q14
   let q22 := Tropic.Op.sub q14 q19 q11
   let q23 : (Tropic.Basis q14) := { base := 21, env := Tropic.fork q14 4 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q20) fun h => q21) (Tropic.fork q14 2 (fun h => q16) (Tropic.fork q14 3 (fun h => q18) fun h => q15)))
                                       (Tropic.fork q14 7 (Tropic.fork q14 5 (fun h => q11) (Tropic.fork q14 6 (fun h => q10) fun h => Tropic.Op.sub q14 q16 q15)) (Tropic.fork q14 8 (fun h => q17) (Tropic.fork q14 9 (fun h => q22) fun h =>
     q19))) }
   have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q14 q23 4 q15 21 rfl rfl) _ _ (Tropic.spot_intro q14 q23 5 q11 21 rfl rfl) _ _ (Tropic.spot_intro q14 q23 6 q10 21 rfl rfl) (Tropic.Op.subRow q14 q10 q11)
   have q25 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q14 q23 7 _ 21 rfl rfl) _ _ (Tropic.spot_intro q14 q23 4 q15 21 rfl rfl) _ _ (Tropic.spot_intro q14 q23 2 q16 21 rfl rfl) (Tropic.Op.subRow q14 q16 q15)
   have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q24) _ q25
   have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q14 q23 9 q22 21 rfl rfl) _ _ (Tropic.spot_intro q14 q23 5 q11 21 rfl rfl) _ _ (Tropic.spot_intro q14 q23 10 q19 21 rfl rfl) (Tropic.Op.subRow q14 q19 q11)
   have q28 := Tropic.Lin.rzPlus _ _ _ q27 _ (@Tropic.Lin.rzNeg q14 q23 _ (@Tropic.Lin.radd q14 q23 q20 _ (@Tropic.spot_intro q14 q23 0 q20 21 rfl rfl) q10 _ (Tropic.spot_intro q14 q23 6 q10 21 rfl rfl) q19 _
     (Tropic.spot_intro q14 q23 10 q19 21 rfl rfl) (@Tropic.Op.subRow q14 q19 q10)))
   have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q14 q23 _ (@Tropic.Lin.radd q14 q23 q18 _ (@Tropic.spot_intro q14 q23 3 q18 21 rfl rfl) q17 _ (@Tropic.spot_intro q14 q23 8 q17 21 rfl rfl) q16 _
     (Tropic.spot_intro q14 q23 2 q16 21 rfl rfl) (@Tropic.Op.subRow q14 q16 q17))) _ q28
   have q30 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q29)
   have q31 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q17)
   have q32 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q14 q23 8 q17 21 rfl rfl) q31
   have q33 := Tropic.Lin.plus _ _ _ _ _ q30 (Tropic.Pack.spot (Nat.pow 21 8)) q32
   let q36 := Tropic.Step.two q14
   have q37 := Tropic.Lin.ofZero _ _ false q16 _ (@Tropic.Lin.rzNeg q14 q23 _ (@Tropic.Lin.radd q14 q23 q18 _ (@Tropic.spot_intro q14 q23 3 q18 21 rfl rfl) q17 _ (Tropic.spot_intro q14 q23 8 q17 21 rfl rfl) q16 _
     (Tropic.spot_intro q14 q23 2 q16 21 rfl rfl) (@Tropic.Op.subRow q14 q16 q17)))
   have q38 := Tropic.Lin.ofGood _ _ false q16 false _ _ (Tropic.spot_intro q14 q23 8 q17 21 rfl rfl) rfl
   let q42 := Scale.res G (Q 506000000)
   have q44 := @Iff.mp _ (¬Tropic.Cmp q14 q42 q21 q20) (@Iff.refl _) g
   have q52 := @Iff.mp _ (Tropic.Good q14 true true q22) (Tropic.Op.leSub q14 q19 q11) e
   have q53 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q14 q23 9 q22 21 rfl rfl) q52
   have q67 := Tropic.checked q14 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))))) 21 rfl rfl
   have q69 := fun (q1 : ¬AlmostLE (nGoal G) q10 q11) => have q43 := (fun (q41 : ¬Tropic.Cmp q14 q42 q21 q16) => q1 (@Iff.mpr _ _ (@Iff.refl _) q41) :); have q45 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43)
     (Tropic.Step.cmp_z _ _ _ _ q44) :); have q47 := (fun (q35 : ¬Tropic.Cmp q14 q36 q16 q18) => have q39 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q14 q23 3 q18 21 rfl rfl) q35 :); have q40 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 21 8)) q38 (Tropic.Pack.spot (Nat.pow 21 3)) q39 :); (Tropic.Lin.finish q14 q23 false q16 false (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q14 q23 2 q16 21 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8))
     (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q40) 0 (@Tropic.checked q14 q23 _ 21 rfl rfl) q45 :) :); have q49 := (fun (q34 : ¬Tropic.Good q14 false false (Tropic.Op.sub q14 q16 q15)) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q45 (Tropic.Op.maxComp q14 q15 q17 q34) :); have q50 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q49) :); have q51 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _
     (@Tropic.spot_intro q14 q23 7 _ 21 rfl rfl) q50 :); have q60 := (fun (q57 : Tropic.Good q14 true true q18) => have q58 := (Tropic.Step.sign_zero _ q18 (Tropic.Op.maxY q14 q15 q17) q57 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q47) q45 q58 :) :); have q62 := (fun (q12 : ¬Tropic.Promo q14 false q18 q20) => have q54 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q23 0 q20 21 rfl rfl) q12 :);
     have q55 := (Tropic.Lin.plus q14 q23 true q18 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) q53 (Tropic.Pack.spot (Nat.pow 21 0)) q54 :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 7))) q51 _ q55 :); (Tropic.Lin.finish q14 q23 true q18 true (Tropic.Pack.spot (Nat.pow 21 3)) (@Tropic.spot_intro q14 _ 3 q18 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot
     (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10)))))))) (Tropic.Pack.spot (Nat.pow 21 8)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.spot (Nat.pow 21 0))))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q56) 0
     (@Tropic.checked q14 q23 _ 21 rfl rfl) q60 :) :); have q63 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q62) :); have q64 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q45 :);
     have q65 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q23 1 q21 21 rfl rfl) _ _ (Tropic.spot_intro q14 q23 2 q16 21 rfl rfl) (Classical.byContradiction q43) (Tropic.Step.cmp_z _ _ _ _ q44) (Tropic.Mag.rootMark q14 q42) :);
     have q66 := (Tropic.Mag.plus _ _ _ _ q65 _ (@Tropic.Mag.plus q14 q23 q42 _ (@Tropic.Mag.weak q14 q23 q42 q36 q16 _ (Tropic.spot_intro q14 q23 2 q16 21 rfl rfl) q18 _ (Tropic.spot_intro q14 q23 3 q18 21 rfl rfl)
     (Classical.byContradiction q47) q45 (@Tropic.Mag.twoMark q14 q42)) _ (@Tropic.Mag.weak q14 q23 q42 q36 q18 _ (Tropic.spot_intro q14 q23 3 q18 21 rfl rfl) q20 _ (Tropic.spot_intro q14 q23 0 q20 21 rfl rfl) q63 q64
     (@Tropic.Mag.twoMark q14 q42))) :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q23 0 q20 21 rfl rfl) _ _ (Tropic.spot_intro q14 q23 1 q21 21 rfl rfl) q44 (Tropic.Step.cmp_link _ q36 _ _ q63 q64) _ q66 q67 :);
     (Tropic.Mag.finish _ _ q68 :)
   exact Classical.byContradiction q69)

set_option maxHeartbeats 4000000 in
theorem primed : d.First := by
  constructor
  · intro r u h
    have k : Rect r (markMore r u) {u} ∅ := by
      unfold Rect
      (suffices q0 : ∀ (capture : ℕ) (r : Finset (Bool × Fin capture)), ∀ u ∉ r, ∀ (i : Bool × Fin capture), (i ∈ r ↔ i ∈ insert u r) ∧ (Membership.mem (γ := Finset (Bool × Fin capture)) {u} i ↔ Membership.mem (γ := Finset
         (Bool × Fin capture)) ∅ i) ∨ (i ∈ r ↔ Membership.mem (γ := Finset (Bool × Fin capture)) ∅ i) ∧ (Membership.mem (γ := Finset (Bool × Fin capture)) {u} i ↔ i ∈ insert u r) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q4 := GermKit.U.standard Type
          let q27 := HFinset Pairing
          let q55 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty Pairing
          have q80 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :); have q78 := (fun
            (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 506000000) q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ =>
            Fin ρ.2) _ _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bank _ (fun i => Fin (q2 i)) q5 q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q8 :);
            have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Pairing _ (fun i => Bool × Fin (q2 i)) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q10 :);
            have q77 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → Finset (Bool × Fin (q2 (q12.run i)))) (q14 : Rep q12.stage r q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool)
            (@Transfer.Prog.models_empty q12.stage) (@Transfer.tr_std q12.stage Type Bool) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bank _ (fun i => Fin (q2 (q12.run i))) q15 (@Transfer.Prog.rep_readType _ _ _ _ _
            (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q12.stage) (@Rep.reidx q1 _ _ _ q2 q3 q12))) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q16 :); have q76 := (fun
            (q18 : Reidx q12.stage) (q19 : (i : ShelfModel.Sample) → Bool × Fin (q2 (q12.run (q18.run i)))) (q20 : Rep q18.stage u q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool)
            (@Transfer.Prog.models_empty q18.stage) (@Transfer.tr_std q18.stage Type Bool) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q2 (q12.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage)
            (Rep.reidx (Rep.reidx q3 q12) q18) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bank _ (fun i => Fin (q2 (q12.run
            (q18.run i)))) q21 q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Pairing _ (fun i => Bool × Fin (q2 (q12.run (q18.run i))))
            (@Transfer.Prog.models_empty q18.stage) q25 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q27 _ r _ (fun i => q13 (q18.run i)) q26 (Rep.reidx q14 q18) :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
            ρ.1.2) Pairing _ u _ q19 q28 q20 :); have q30 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q29 :); have q74 := (fun (q31 : Reidx q18.stage) (q32 : ∀ (i : ShelfModel.Sample), q19 (q31.run i) ∉ q13 (q18.run
            (q31.run i))) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q31.stage) (@Transfer.tr_std q31.stage Type Bool) :); have q34 := (Transfer.Prog.models_push _
            (fun ρ => Type) q4 _ Bank _ (fun i => Fin (q2 (q12.run (q18.run (q31.run i))))) q33 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q31.stage)
            (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q12) q18) q31))) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q34 :); have q69 := (fun (q36 : NSA.Obj.El Pairing) (q37 : Reidx q31.stage)
            (q38 : (i : ShelfModel.Sample) → Bool × Fin (q2 (q12.run (q18.run (q31.run (q37.run i)))))) (q39 : Rep q37.stage q36 q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool)
            (@Transfer.Prog.models_empty q37.stage) (@Transfer.tr_std q37.stage Type Bool) :); have q41 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q18) q31) q37 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
            (fixed ℕ) _ N _ (fun i => q2 (q12.run (q18.run (q31.run (q37.run i))))) (@Transfer.Prog.models_empty q37.stage) q41 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q42 :);
            have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bank _ (fun i => Fin (q2 (q12.run (q18.run (q31.run (q37.run i)))))) q40 q43 :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q44 :);
            have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Pairing _ (fun i => Bool × Fin (q2 (q12.run (q18.run (q31.run (q37.run i)))))) (@Transfer.Prog.models_empty q37.stage) q45 :);
            have q47 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q27 _ r _ (fun i => q13 (q18.run (q31.run (q37.run i)))) q46 (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r _ (Rep.reidx q14 q18) q31) q37) :);
            have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Pairing _ q36 _ q38 q47 q39 :); have q49 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
            (fixed ℕ) _ (QN 506000000) _ (fun i => q2 (q12.run (q18.run (q31.run (q37.run i))))) (@Transfer.Prog.models_empty q37.stage) q41 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Bool × Fin ρ.2) Pairing _ u _ (fun i => q19
            (q31.run (q37.run i))) q50 (Rep.reidx (Rep.reidx q20 q31) q37) :); have q52 := (Rep.reidx (@Rep.reidx _ _ _ r _ (Rep.reidx q14 q18) q31) q37 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Finset
            (Bool × Fin ρ.1.2)) Reads _ r _ (fun i => q13 (q18.run (q31.run (q37.run i)))) q51 q52 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (markMore._proof_1 r u) _ q53 :); have q56 := (@Transfer.Prog.models_push q37.stage
            ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) q27 q55 (markMore r u) (fun i => ⟨PUnit.unit, Bool × Fin (q2 (q12.run (q18.run (q31.run (q37.run i)))))⟩) (fun i => insert (q19 (q31.run (q37.run i))) (q13 (q18.run (q31.run
            (q37.run i))))) q46 q54 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Pairing _ q36 _ q38 q56 q39 :); have q58 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q57 :);
            have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSingletonEl._proof_1 Pairing u) _ (@Transfer.Prog.models_push _ _ _ _ q55 u _ _ q46 (Rep.reidx (Rep.reidx q20 q31) q37)) :);
            have q60 := (@Transfer.Prog.models_push q37.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) q27 q55 ({u}) (fun i => ⟨PUnit.unit, Bool × Fin (q2 (q12.run (q18.run (q31.run (q37.run i)))))⟩) (fun i => {q19 (q31.run
            (q37.run i))}) q46 q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Pairing _ q36 _ q38 q60 q39 :); have q62 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q61 :);
            have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instEmptyCollectionEl._proof_1 Pairing) _ q46 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q27 _ ∅ _ (fun i => ∅) q46 q63 :);
            have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Pairing _ q36 _ q38 q64 q39 :); have q66 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q65 :); have q67 := (Transfer.tr_and _ _ _ _
            (Transfer.tr_iff _ _ _ _ q49 q58) (Transfer.tr_iff _ _ _ _ q62 q66) :); (Transfer.tr_or _ _ _ _ q67 (@Transfer.tr_and _ _ _ _ _ (@Transfer.tr_iff _ _ _ _ _ q49 q66) (@Transfer.tr_iff _ _ _ _ _ q62 q58)) :) :);
            have q70 := (@Transfer.tr_all q31.stage Pairing (fun i => Bool × Fin (q2 (q12.run (q18.run (q31.run i))))) (fun (i : NSA.Obj.El Pairing) => (i ∈ r ↔ i ∈ markMore r u) ∧ (Membership.mem
            (γ := NSA.Obj.El q27) {u} i ↔ Membership.mem (γ := NSA.Obj.El q27) ∅ i) ∨ (i ∈ r ↔ Membership.mem (γ := NSA.Obj.El q27) ∅ i) ∧ (Membership.mem (γ := NSA.Obj.El q27) {u} i ↔ i ∈ markMore r u)) (fun (i : ShelfModel.Sample)
            (i_1 : Bool × Fin (q2 (q12.run (q18.run (q31.run i))))) => (Membership.mem (γ := Finset (Bool × Fin (q2 (q12.run (q18.run (q31.run i)))))) (q13 (q18.run (q31.run i))) i_1 ↔ Membership.mem (γ := Finset (Bool × Fin (q2 (q12.run
            (q18.run (q31.run i)))))) (insert (q19 (q31.run i)) (q13 (q18.run (q31.run i)))) i_1) ∧ (Membership.mem (γ := Finset (Bool × Fin (q2 (q12.run (q18.run (q31.run i)))))) {q19 (q31.run i)} i_1 ↔ Membership.mem (γ := Finset
            (Bool × Fin (q2 (q12.run (q18.run (q31.run i)))))) ∅ i_1) ∨ (Membership.mem (γ := Finset (Bool × Fin (q2 (q12.run (q18.run (q31.run i)))))) (q13 (q18.run (q31.run i))) i_1 ↔ Membership.mem (γ := Finset (Bool × Fin (q2 (q12.run
            (q18.run (q31.run i)))))) ∅ i_1) ∧ (Membership.mem (γ := Finset (Bool × Fin (q2 (q12.run (q18.run (q31.run i)))))) {q19 (q31.run i)} i_1 ↔ Membership.mem (γ := Finset (Bool × Fin (q2 (q12.run (q18.run (q31.run i)))))) (insert
            (q19 (q31.run i)) (q13 (q18.run (q31.run i)))) i_1)) q35 q69 :); have q72 := (fun (q71 : ShelfModel.Sample) => q0 _ _ _ (q32 q71) :); (Transfer.doneBase q31.stage _ (Transfer.finish _ _ q70 q72) :) :);
            (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_not _ _ q30) q74 :) :); (Transfer.discharge _ _ Pairing _ _ q17 q76 :) :); (Transfer.discharge _ _ Reads _ _ q11 q77 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q78 :)
          exact Transfer.doneClose _ _ q80); clear r u h; intro capture r u h); intro i; by_cases e : i = u <;> simp [e,h]
    apply (z.near base _).symm.trans
    have t := (z.cast_thin k).near
    rw [cast_empty, Ray.plus_zero] at t
    exact (t.symm.mono (by (set_option backward.isDefEq.respectTransparency false in
                            rename_i qi1 _ _ _
                            let q2 := Q 506000000
                            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                            let q6 := Tropic.Step.one q5
                            have q7 := @Nat.le_of_ble_eq_true (Nat.succ 509100000) 510000000 rfl
                            let q8 := Q 509100000
                            have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q8 (Q 510000000) q6) (@Iff.refl _) (Q_gap q7)
                            have q10 := Tropic.Step.cmp_link q5 (Scale.v G) (Q 510000000) q6 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q9)
                            let q11 := Scale.R.val (Scale.res G q2)
                            let q12 := q2 - q11
                            let q13 := Scale.R.val (Scale.res G q8)
                            let q14 := q8 - q13
                            let q15 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q12) fun h => q6) (Tropic.fork q5 2 (fun h => q11) (Tropic.fork q5 3 (fun h => q8) fun h =>
                                                               Tropic.Step.cost q5 q13))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q13) (Tropic.fork q5 6 (fun h => q2) fun h => Tropic.Step.cost q5 q2)) (Tropic.fork q5 8 (fun h => q14)
                              (Tropic.fork q5 9 (fun h => Q 510000000) fun h => Tropic.Step.cost q5 q8))) }
                            have q16 := Tropic.spot_intro q5 q15 4 (Tropic.Step.cost q5 q13) 9 rfl rfl
                            let q17 := Tropic.Mag.join q5 (Tropic.Mag.join q5 q2 q13) (Scale.v G)
                            have q18 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q17)
                            have q19 := Tropic.Mag.marked _ _ _ _ _ q16 (Tropic.Mag.rightMark _ _ _ _ q18)
                            have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 1 q6 9 rfl rfl))) _ q19
                            have q25 := Tropic.spot_intro q5 q15 9 (Q 510000000) 9 rfl rfl
                            have q26 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q6 9 rfl rfl) _ _ q25 q9 q10 _ (@Tropic.Mag.weak q5 q15 _ _ _ _ q25 q6 _ (Tropic.spot_intro q5 q15 1 q6 9 rfl rfl) (@tall _ qi1)
                              (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.rightMark q5 _ q8 _ (@Tropic.Mag.rootMark q5 _))) (@Tropic.checked q5 q15 _ 9 rfl rfl)
                            have q27 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 509100000 rfl
                            have q28 := @Iff.mp _ (¬Tropic.Cmp q5 q2 q8 q6) (@Iff.refl _) (Q_gap q27)
                            have q29 := Tropic.spot_intro q5 q15 10 (Tropic.Step.cost q5 q8) 9 rfl rfl
                            have q30 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q8 (Scale.v G))
                            let q31 := Tropic.Step.two q5
                            have q32 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q5 q15 3 q8 9 rfl rfl) _ _ q29 (Tropic.Step.cost_lb q5 q8) (Tropic.Step.cmp_z _ _ _ _ q28) q30
                            have q33 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q15 _ q8 _ (@Tropic.spot_intro q5 q15 10 _ 9 rfl rfl) (@Tropic.Mag.leftMark q5 _ q8 _ (@Tropic.Mag.rootMark q5 _))) _ q32
                            have q34 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q15 _ _ (@Tropic.Mag.ofOne q5 q15 _ (Tropic.spot_intro q5 q15 1 q6 9 rfl rfl))) _ q33
                            have q37 := fun (q24 : ¬Tropic.Cmp q5 (Scale.v G) q8 q6) => have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q15 3 q8 9 rfl rfl) q24 q10 _ q34
                              (@Tropic.checked q5 q15 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q26 q35) :)
                            have q38 := Tropic.Op.impApp _ _ (@Scale.res_approx G q8) (Classical.byContradiction q37)
                            have q39 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q14) (@Iff.refl _) q38
                            have q41 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q5 q15 1 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q15 3 q8 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q10
                            have q44 := fun (q23 : Tropic.Promo q5 true q8 q14) => have q40 := (Tropic.Step.cmp_link _ q31 _ _ (Tropic.Step.promo_cmp _ _ _ _ q23) (Tropic.Step.cmp_z _ _ _ _ q28) :);
                              have q42 := (Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q5 q15 3 q8 9 rfl rfl) _ _ (Tropic.spot_intro q5 q15 8 q14 9 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q23) (Tropic.Step.cmp_z _ _ _ _ q28)
                              (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 8 q14 9 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q6 9 rfl rfl) q39 q40 _
                              (Tropic.Mag.plus _ _ _ _ q41 _ q42) (@Tropic.checked q5 q15 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q43 :)
                            have q45 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q15 8 q14 9 rfl rfl) q44
                            have q49 := fun (q21 : ¬Tropic.Promo q5 true q8 q13) => have q22 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q15 5 q13 9 rfl rfl) q21 :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 9 5))) q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8))) q45 :); have q47 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q15 _ q8 _ (@Tropic.Lin.radd q5 q15 q14 _
                              (@Tropic.spot_intro q5 q15 8 q14 9 rfl rfl) q13 _ (Tropic.spot_intro q5 q15 5 q13 9 rfl rfl) q8 _ (Tropic.spot_intro q5 q15 3 q8 9 rfl rfl) (@Tropic.Op.subRow q5 q8 q13))) _ q46 :);
                              (Tropic.Lin.finish q5 q15 true q8 true (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q5 q15 3 q8 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 8))
                                 (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 9 8))))) q47 0 (@Tropic.checked q5 q15 _ 9 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 _ q8) (@And.left _ _ (@Q_large _))) :)
                            have q50 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q49)
                            have q51 := Tropic.Step.cmp_link _ q31 _ _ q50 (Tropic.Step.cmp_z _ _ _ _ q28)
                            have q52 := Tropic.Mag.weak q5 q15 q17 q31 q13 (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.spot_intro q5 q15 5 q13 9 rfl rfl) (Tropic.Step.cost q5 q13) (Tropic.Pack.spot (Nat.pow 9 4)) q16
                              (Tropic.Step.cost_lb q5 q13) q51 (Tropic.Mag.twoMark q5 q17)
                            have q53 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q5 q15 3 q8 9 rfl rfl) _ _ (Tropic.spot_intro q5 q15 5 q13 9 rfl rfl) q50 (Tropic.Step.cmp_z _ _ _ _ q28) (Tropic.Mag.twoMark q5 q17)
                            have q54 := Tropic.Mag.plus _ _ _ _ q20 _ (Tropic.Mag.plus _ _ _ _ q52 _ q53)
                            have q55 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                              (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5)))) (Tropic.Pack.plus
                              (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))))) 9 rfl rfl
                            have q56 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q15 3 q8 9 rfl rfl) q28 q10 _ q54 q55
                            have q61 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q15 1 q6 9 rfl rfl)
                            have q62 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q15 7 _ 9 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q18)
                            have q65 := fun (q63 : Tropic.Good q5 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (@And.left _ _ (@Q_large _))
                              (Tropic.Step.of_zero q5 q2 true q63)
                            have q66 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q5 q15 6 q2 9 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 7 _ 9 rfl rfl) (Tropic.Step.cost_lb q5 q2) q65 (Tropic.Mag.twoMark q5 q17)
                            have q67 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q17 _ q61) _ (Tropic.Mag.plus _ _ _ _ q62 _ q66)
                            have q74 := Tropic.Lin.ofZero _ _ false q11 _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 q12 _ (@Tropic.spot_intro q5 q15 0 q12 9 rfl rfl) q11 _ (Tropic.spot_intro q5 q15 2 q11 9 rfl rfl) q2 _
                              (Tropic.spot_intro q5 q15 6 q2 9 rfl rfl) (@Tropic.Op.subRow q5 q2 q11)))
                            have q76 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q15 _ _ q61) _ (@Tropic.Mag.marked q5 q15 _ q13 _ q16 (@Tropic.Mag.rightMark q5 _ q2 q13 (@Tropic.Mag.rootMark q5 _)))
                            have q77 := Tropic.Mag.plus _ _ _ _ q76 _ (@Tropic.Mag.plus q5 q15 _ _ (@Tropic.Mag.weak q5 q15 _ q31 q13 _ (Tropic.spot_intro q5 q15 5 q13 9 rfl rfl) _ _ q16 (Tropic.Step.cost_lb q5 q13) q51
                              (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q15 _ q31 q8 _ (Tropic.spot_intro q5 q15 3 q8 9 rfl rfl) q13 _ (Tropic.spot_intro q5 q15 5 q13 9 rfl rfl) q50 (Tropic.Step.cmp_z _ _ _ _ q28)
                              (@Tropic.Mag.twoMark q5 _)))
                            have q78 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q15 3 q8 9 rfl rfl) q28 q10 _ q77 q55
                            have q79 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q15 _ _ q61) _ (@Tropic.Mag.marked q5 q15 _ q2 _ (@Tropic.spot_intro q5 q15 7 _ 9 rfl rfl) (@Tropic.Mag.leftMark q5 _ q2 q13
                              (@Tropic.Mag.rootMark q5 _)))
                            have q91 := fun (q1 : ¬Grow (pearl G) (nGoal G) 1) => have q58 := (fun (q57 : Tropic.Cmp q5 q13 q11 q6) => q1 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q57) :); have q59 := (Tropic.Mag.weak _ _ _ _ _ _
                              (Tropic.spot_intro q5 q15 2 q11 9 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q6 9 rfl rfl) (@Scale.R.mod G (Scale.res G q2)) (Tropic.Step.cmp_z _ _ _ _ q58) (@Tropic.Mag.rightMark q5 q17 _ _
                              (Tropic.Mag.rootMark q5 q17)) :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q15 2 q11 9 rfl rfl) q58 q10 _ q59
                              (@Tropic.checked q5 q15 _ 9 rfl rfl) :); have q70 := (fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) q2 q6) => have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q6 9 rfl rfl) _ _
                              (Tropic.spot_intro q5 q15 6 q2 9 rfl rfl) q3 q10 _ q67 (@Tropic.checked q5 q15 _ 9 rfl rfl) :); have q69 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q56 q60) q68 :);
                              (Tropic.Mag.finish _ _ q69 :) :); have q71 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q70) :); have q72 := (@Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q12) (@Iff.refl _) q71 :);
                              have q83 := (fun (q75 : Tropic.Cmp q5 q31 q11 q2) => have q80 := (Tropic.Mag.plus _ _ _ _ q79 _ (@Tropic.Mag.plus q5 q15 _ _ (@Tropic.Mag.weak q5 q15 _ q31 q2 _ (Tropic.spot_intro q5 q15 6 q2 9 rfl rfl) _ _
                              (@Tropic.spot_intro q5 q15 7 _ 9 rfl rfl) (Tropic.Step.cost_lb q5 q2) q65 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q15 _ q31 q11 _ (Tropic.spot_intro q5 q15 2 q11 9 rfl rfl) q2 _
                              (Tropic.spot_intro q5 q15 6 q2 9 rfl rfl) q75 (Tropic.Step.cmp_z _ _ _ _ q58) (@Tropic.Mag.twoMark q5 _))) :); have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q6 9 rfl rfl) _ _
                              (Tropic.spot_intro q5 q15 2 q11 9 rfl rfl) q58 q10 _ q80 (@Tropic.checked q5 q15 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q78 q81) :) :);
                              have q84 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q15 6 q2 9 rfl rfl) q83 :); have q88 := (fun (q73 : ¬Tropic.Cmp q5 q31 q11 q12) =>
                              have q85 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q15 0 q12 9 rfl rfl) q73 :); have q86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))) q84
                              (Tropic.Pack.spot (Nat.pow 9 0)) q85 :); (Tropic.Lin.finish q5 q15 false q11 true (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.spot_intro q5 q15 2 q11 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 9 6))) (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Lin.plus _ _ _ _ _ q74 _ q86) 0 (@Tropic.checked q5 q15 _ 9 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q58) :) :); have q89 := (Tropic.Step.cmp_link _ _ _ _
                              (Classical.byContradiction q88) (Tropic.Step.cmp_z _ _ _ _ q58) :); have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 9 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 9 rfl rfl) q72 q89 _
                              (@Tropic.Mag.plus q5 q15 _ _ (@Tropic.Mag.strong q5 q15 _ q13 q6 _ (Tropic.spot_intro q5 q15 1 q6 9 rfl rfl) q11 _ (Tropic.spot_intro q5 q15 2 q11 9 rfl rfl) q58 q10) _ (@Tropic.Mag.weak q5 q15 _ q31 q11 _
                              (Tropic.spot_intro q5 q15 2 q11 9 rfl rfl) q12 _ (Tropic.spot_intro q5 q15 0 q12 9 rfl rfl) (Classical.byContradiction q88) (Tropic.Step.cmp_z _ _ _ _ q58) (Tropic.Mag.twoMark q5 (Scale.v G))))
                              (@Tropic.checked q5 q15 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q90 :)
                            exact Classical.byContradiction q91))).trans ((z.near base r).add (z.near base {u}))
  · simpa using (z.near base ∅).symm
  · intro u
    change ¬ (d.Y {u} plus).energy ≺ₐ[_] _
    have k := z.energy base {u}
    rw [X,ink_singleton] at k
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4
     have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
     have q3 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q2
     have q4 := @instHFiniteProdObj _ _ qi2 q3
     have q5 := @testable_prod _ _ instTestableLevel instTestableJog
     have q6 := @testable_prod _ _ qi3 (@testable_prod _ _ instTestableThrow q5)
     have q7 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
     have q8 := @instNonemptyElProdObj _ _ instNonemptyElThrow q7
     have q9 := @instNonemptyElProdObj _ _ qi4 q8
     let q10 := Ray.energy (Deck.Y d {u} plus)
     let q11 := Scale.v locPrice
     have q13 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q14 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 }
     let q15 := Tropic.Step.one q14
     let q17 := Q 100
     let q18 := Tropic.Step.zero q14
     have q20 := fun (q16 : Tropic.Good q14 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q14 true true q17) (Tropic.Op.ltNot q14 q18 q17) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q14 q17 true q16)
     have q21 := Tropic.Step.cmp_link q14 q11 q17 q15 (@And.right _ _ (@QS_cmp _)) q20
     have q22 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 510000000 rfl
     let q23 := Q 506000000
     have q24 := @Iff.mp _ (¬Tropic.Cmp q14 q23 (Q 510000000) q15) (@Iff.refl _) (Q_gap q22)
     let q25 := Scale.R.val (Scale.res G q11)
     let q26 := q11 - q25
     let q27 := Tropic.Step.cost q14 q25
     let q28 := Tropic.Step.cost q14 q11
     let q29 := Ray.energy (z.pool {dot u})
     let q30 := Scale.R.val q29
     let q31 := Scale.R.val q10
     let q32 := q30 - q31
     let q33 := Scale.R.val (Scale.res G q23)
     let q34 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q31
     let q35 := q23 - q33
     let q36 : (Tropic.Basis q14) := { base := 11, env := Tropic.fork q14 8 (Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q26) fun h => q15) (Tropic.fork q14 2 (fun h => q27) fun h => q25)) (Tropic.fork q14 5
                                         (Tropic.fork q14 4 (fun h => Q 510000000) fun h => q11) (Tropic.fork q14 6 (fun h => q23) (Tropic.fork q14 7 (fun h => Tropic.Step.cost q14 q23) fun h => q28)))) (Tropic.fork q14 12
       (Tropic.fork q14 10 (Tropic.fork q14 9 (fun h => q17) fun h => q32) (Tropic.fork q14 11 (fun h => q30) fun h => Tropic.Step.cost q14 q33)) (Tropic.fork q14 14 (Tropic.fork q14 13 (fun h => q33) fun h => q31) (Tropic.fork q14 15
       (fun h => q34) (Tropic.fork q14 16 (fun h => q18) fun h => q35)))) }
     have q37 := Tropic.spot_intro q14 q36 4 (Q 510000000) 11 rfl rfl
     let q38 := Tropic.Mag.join q14 q23 (Scale.v G)
     let q39 := Tropic.Mag.join q14 q38 q17
     have q40 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q14 q39)
     have q41 := Tropic.Mag.weak _ _ _ _ _ _ q37 _ _ (Tropic.spot_intro q14 q36 1 q15 11 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q24) (Tropic.Mag.rightMark _ _ _ _ q40)
     have q42 := Tropic.checked q14 q36 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 11 4))))) 11 rfl rfl
     have q43 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q36 1 q15 11 rfl rfl) _ _ q37 q24 q21 _ q41 q42
     let q45 := Tropic.Step.two q14
     have q46 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q14 q36 1 q15 11 rfl rfl)
     have q47 := Tropic.Mag.ofUnit _ _ q45 _ (Tropic.Mag.negUnit _ _ _ q46)
     have q50 := fun (q48 : Tropic.Good q14 false false q28) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q48)
     have q54 := @Iff.mp _ (¬Tropic.Cmp q14 q45 q17 q15) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q55 := Tropic.checked q14 q36 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 11 9))))) 11 rfl rfl
     have q57 := fun (q44 : Tropic.Cmp q14 q45 q28 q15) => have q51 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q36 8 q28 11 rfl rfl) _ _ (Tropic.spot_intro q14 q36 1 q15 11 rfl rfl) q44 q50 (Tropic.Mag.rootMark q14 q45) :);
       have q52 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q36 8 q28 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q47 _ q51) (@Tropic.checked q14 q36 _ 11 rfl rfl) :); have q53 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q14 q36 9 q17 11 rfl rfl) _ _ (Tropic.spot_intro q14 q36 1 q15 11 rfl rfl) (@And.right _ _ (@QS_cmp _)) q20 q52 :); have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q36 1 q15 11 rfl rfl) _ _
       (Tropic.spot_intro q14 q36 9 q17 11 rfl rfl) q54 q21 _ q53 q55 :); (Tropic.Mag.finish _ _ q56 :)
     have q58 := Tropic.Step.cmp_link _ q45 _ _ (Tropic.Step.cost_ub _ _ q57) q50
     have q59 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q14 q39)
     have q60 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q36 5 q11 11 rfl rfl) _ _ (Tropic.spot_intro q14 q36 1 q15 11 rfl rfl) (@And.left _ _ (@QS_cmp _)) q58 q59
     have q62 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q14 q36 7 _ 11 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q40)
     have q63 := @Nat.le_of_ble_eq_true (Nat.succ 100) 506000000 rfl
     have q64 := @Iff.mp _ (¬Tropic.Cmp q14 q17 q23 q15) (@Iff.refl _) (Q_gap q63)
     have q65 := Tropic.spot_intro q14 q36 7 (Tropic.Step.cost q14 q23) 11 rfl rfl
     have q66 := Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q14 q36 6 q23 11 rfl rfl) _ _ q65 (Tropic.Step.cost_lb q14 q23) (Tropic.Step.cmp_z _ _ _ _ q64) (Tropic.Mag.twoMark q14 q39)
     have q67 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q39 _ q46) _ (Tropic.Mag.plus _ _ _ _ q62 _ q66)
     have q68 := Tropic.checked q14 q36 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))))) 11 rfl rfl
     have q69 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q36 1 q15 11 rfl rfl) _ _ (Tropic.spot_intro q14 q36 6 q23 11 rfl rfl) q64 q21 _ q67 q68
     have q71 := fun (q12 : ¬Tropic.Cmp q14 (Scale.v G) q11 q15) => have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q36 1 q15 11 rfl rfl) _ _ (Tropic.spot_intro q14 q36 5 q11 11 rfl rfl) q12 q21 _ q60
       (@Tropic.checked q14 q36 _ 11 rfl rfl) :); have q70 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q43 q61) q69 :); (Tropic.Mag.finish _ _ q70 :)
     have q72 := Tropic.Op.impApp _ _ (@Scale.res_approx G q11) (Classical.byContradiction q71)
     have q73 := @Iff.mp _ (¬Tropic.Cmp q14 (Scale.v G) q15 q26) (@Iff.refl _) q72
     have q78 := fun (q76 : Tropic.Cmp q14 q33 q15 q32) => Iff.mp (@Iff.refl _) k (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q76)
     have q80 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q14 q36 10 q32 11 rfl rfl) _ _ (Tropic.spot_intro q14 q36 14 q31 11 rfl rfl) _ _ (Tropic.spot_intro q14 q36 11 q30 11 rfl rfl) (Tropic.Op.subRow q14 q30 q31)
     have q81 := Tropic.Lin.rzPlus _ _ _ q80 _ (@Tropic.Lin.rzNeg q14 q36 _ (@Tropic.Lin.radd q14 q36 q34 _ (@Tropic.spot_intro q14 q36 15 q34 11 rfl rfl) q31 _ (Tropic.spot_intro q14 q36 14 q31 11 rfl rfl) q18 _
       (@Tropic.spot_intro q14 q36 16 q18 11 rfl rfl) (@Tropic.Op.subRow q14 q18 q31)))
     have q82 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q18)
     have q83 := Tropic.Lin.ofGood _ _ _ q30 _ _ _ (Tropic.spot_intro q14 q36 16 q18 11 rfl rfl) q82
     have q84 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q30 _ q81) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 16))) q83
     have q93 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q18)
     have q94 := Tropic.Lin.ofGood _ _ _ q34 _ _ _ (Tropic.spot_intro q14 q36 16 q18 11 rfl rfl) q93
     have q102 := fun (q100 : ¬Grow (price G) 1 q29) => @Iff.mp _ (¬¬Grow (price G) 1 q29) (@Iff.refl _) (@hot _ _ _ _ _ qi2 qi3 qi4 pos z (dot u)) (@Iff.mpr _ _ (@Iff.refl _) q100)
     have q103 := @Iff.mp _ (Tropic.Cmp q14 q25 q15 q30) (@RTrop.grow G (price G) 1 q29) (Classical.byContradiction q102)
     have q106 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q36 1 q15 11 rfl rfl) _ _ (Tropic.spot_intro q14 q36 11 q30 11 rfl rfl) q103 q21 (Tropic.Mag.rootMark q14 q25)
     have q113 := @Ray.energy_nonneg G κ C (room T pos) (z.pool {dot u})
     have q114 := @Iff.mp _ (Tropic.Good q14 true false q30) (@RTrop.le G 0 q29) q113
     have q116 := fun (q112 : Tropic.Good q14 true true q30) => Tropic.Step.cmp_link _ _ _ _ q103 q21 (Tropic.Step.sign_zero _ _ q114 q112)
     have q122 := Tropic.Mag.ofUnit _ _ q33 _ (Tropic.Mag.negUnit _ _ _ q46)
     have q125 := fun (q123 : Tropic.Good q14 false false q27) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q123)
     have q132 := Tropic.Mag.twoMark q14 (Tropic.Mag.join q14 q33 q17)
     have q140 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q36 _ _ q46) _ (@Tropic.Mag.marked q14 q36 _ q33 _ (@Tropic.spot_intro q14 q36 12 _ 11 rfl rfl) (@Tropic.Mag.leftMark q14 _ q33 q17 (@Tropic.Mag.rootMark q14 _)))
     have q145 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q14 q38)
     have q146 := Tropic.Mag.weak _ _ _ _ _ _ q37 _ _ (Tropic.spot_intro q14 q36 1 q15 11 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q24) q145
     have q147 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q36 1 q15 11 rfl rfl) _ _ q37 q24 q21 _ q146 q42
     have q148 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q38 _ q46) _ (@Tropic.Mag.plus q14 q36 q38 _ (@Tropic.Mag.marked q14 q36 q38 q23 _ q65 (@Tropic.Mag.leftMark q14 q38 q23 _ (Tropic.Mag.rootMark q14 q38))) _
       (@Tropic.Mag.weak q14 q36 q38 q45 q23 _ (Tropic.spot_intro q14 q36 6 q23 11 rfl rfl) _ _ q65 (Tropic.Step.cost_lb q14 q23) (Tropic.Step.cmp_z _ _ _ _ q64) (@Tropic.Mag.twoMark q14 q38)))
     have q151 := fun (q144 : ¬Tropic.Cmp q14 (Scale.v G) q23 q15) => have q149 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q36 1 q15 11 rfl rfl) _ _ (Tropic.spot_intro q14 q36 6 q23 11 rfl rfl) q144 q21 _ q148 q68 :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q147 q149) :)
     have q152 := Tropic.Op.impApp _ _ (@Scale.res_approx G q23) (Classical.byContradiction q151)
     have q153 := @Iff.mp _ (¬Tropic.Cmp q14 (Scale.v G) q15 q35) (@Iff.refl _) q152
     have q155 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q14 q36 1 q15 11 rfl rfl) _ _ (Tropic.spot_intro q14 q36 6 q23 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q21
     have q158 := fun (q143 : Tropic.Promo q14 true q23 q35) => have q154 := (Tropic.Step.cmp_link _ q45 _ _ (Tropic.Step.promo_cmp _ _ _ _ q143) (Tropic.Step.cmp_z _ _ _ _ q64) :); have q156 := (Tropic.Mag.weak _ _ _ q45 _ _
       (Tropic.spot_intro q14 q36 6 q23 11 rfl rfl) _ _ (Tropic.spot_intro q14 q36 17 q35 11 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q143) (Tropic.Step.cmp_z _ _ _ _ q64) (Tropic.Mag.twoMark q14 (Scale.v G)) :);
       have q157 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q36 17 q35 11 rfl rfl) _ _ (Tropic.spot_intro q14 q36 1 q15 11 rfl rfl) q153 q154 _ (Tropic.Mag.plus _ _ _ _ q155 _ q156) (@Tropic.checked q14 q36 _ 11 rfl rfl) :);
       (Tropic.Mag.finish _ _ q157 :)
     have q159 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q36 17 q35 11 rfl rfl) q158
     have q163 := fun (q141 : ¬Tropic.Promo q14 true q23 q33) => have q142 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q36 13 q33 11 rfl rfl) q141 :); have q160 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 11 13))) q142 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 17))) q159 :); have q161 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 q36 _ q23 _ (@Tropic.Lin.radd q14 q36 q35 _
       (@Tropic.spot_intro q14 q36 17 q35 11 rfl rfl) q33 _ (Tropic.spot_intro q14 q36 13 q33 11 rfl rfl) q23 _ (Tropic.spot_intro q14 q36 6 q23 11 rfl rfl) (@Tropic.Op.subRow q14 q23 q33))) _ q160 :);
       (Tropic.Lin.finish q14 q36 true q23 true (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.spot_intro q14 q36 6 q23 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 17)) (Tropic.Pack.spot
          (Nat.pow 11 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 17))))) q161 0
          (@Tropic.checked q14 q36 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q14 q18 q23) (@And.left _ _ (@Q_large _))) :)
     have q164 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q163)
     have q165 := Tropic.Step.cmp_link _ q45 _ _ q164 (Tropic.Step.cmp_z _ _ _ _ q64)
     have q166 := Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q14 q36 13 q33 11 rfl rfl) _ _ (@Tropic.spot_intro q14 q36 12 _ 11 rfl rfl) (Tropic.Step.cost_lb q14 q33) q165 q132
     have q167 := Tropic.Mag.plus _ _ _ _ q166 _ (@Tropic.Mag.weak q14 q36 _ q45 q23 _ (Tropic.spot_intro q14 q36 6 q23 11 rfl rfl) q33 _ (Tropic.spot_intro q14 q36 13 q33 11 rfl rfl) q164 (Tropic.Step.cmp_z _ _ _ _ q64) q132)
     have q168 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q36 1 q15 11 rfl rfl) _ _ (Tropic.spot_intro q14 q36 6 q23 11 rfl rfl) q64 q21 _ (Tropic.Mag.plus _ _ _ _ q140 _ q167) (@Tropic.checked q14 q36 _ 11 rfl rfl)
     have q180 := fun (q1 : ¬¬Much (price G) q10 1) => have q89 := (fun (q88 : ¬¬Grow (price G) 1 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q88) :); have q91 := (fun (q87 : Tropic.Cmp q14 q25 q15 q31) => Iff.mp (@Iff.refl _)
       (Classical.byContradiction q89) (@Iff.mpr _ _ (@RTrop.grow G _ _ q10) q87) :); have q109 := (fun (q86 : Tropic.Promo q14 false q30 q34) => have q99 := (fun (q92 : ¬Tropic.Cmp q14 q45 q34 q31) =>
       have q95 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q36 14 q31 11 rfl rfl) q92 :); have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 16)) q94 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 14))) q95 :); have q97 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 q36 _ q34 _ (@Tropic.Lin.radd q14 q36 q34 _ (Tropic.spot_intro q14 q36 15 q34 11 rfl rfl) q31 _
       (Tropic.spot_intro q14 q36 14 q31 11 rfl rfl) q18 _ (Tropic.spot_intro q14 q36 16 q18 11 rfl rfl) (@Tropic.Op.subRow q14 q18 q31))) _ q96 :); (Tropic.Lin.finish q14 q36 true q34 false (Tropic.Pack.spot (Nat.pow 11 15))
       (Tropic.spot_intro q14 q36 15 q34 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 15)) (Tropic.Pack.spot (Nat.pow 11 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 16))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 14))))) q97 0 (@Tropic.checked q14 q36 _ 11 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q86) :) :);
       have q104 := (Tropic.Step.cmp_link _ q45 _ _ (Tropic.Step.promo_cmp _ _ _ _ q86) (Tropic.Step.cmp_link _ _ _ _ q103 q21) :); have q105 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q99) q104 :);
       have q107 := (Tropic.Mag.plus _ _ _ _ q106 _ (@Tropic.Mag.plus q14 q36 q25 _ (@Tropic.Mag.weak q14 q36 q25 q45 q30 _ (Tropic.spot_intro q14 q36 11 q30 11 rfl rfl) q34 _ (Tropic.spot_intro q14 q36 15 q34 11 rfl rfl)
       (Tropic.Step.promo_cmp _ _ _ _ q86) (Tropic.Step.cmp_link _ _ _ _ q103 q21) (@Tropic.Mag.twoMark q14 q25)) _ (@Tropic.Mag.weak q14 q36 q25 q45 q34 _ (Tropic.spot_intro q14 q36 15 q34 11 rfl rfl) q31 _
       (Tropic.spot_intro q14 q36 14 q31 11 rfl rfl) (Classical.byContradiction q99) q104 (@Tropic.Mag.twoMark q14 q25))) :); have q108 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q36 14 q31 11 rfl rfl) _ _
       (Tropic.spot_intro q14 q36 1 q15 11 rfl rfl) q91 q105 _ q107 (@Tropic.checked q14 q36 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q108 :) :); have q110 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q14 q36 15 q34 11 rfl rfl) q109 :); have q118 := (fun (q79 : ¬Tropic.Promo q14 true q30 q32) => have q85 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q36 10 q32 11 rfl rfl) q79 :);
       have q111 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))) q85 (Tropic.Pack.spot (Nat.pow 11 15)) q110 :); (Tropic.Lin.finish q14 q36 true q30 true (Tropic.Pack.spot (Nat.pow 11 11))
       (Tropic.spot_intro q14 q36 11 q30 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 10)) (Tropic.Pack.spot (Nat.pow 11 14))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 11 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 15)) (Tropic.Pack.spot (Nat.pow 11 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 16))))))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))) (Tropic.Pack.spot (Nat.pow 11 15)))) (Tropic.Lin.plus _ _ _ _ _ q84 _ q111) 0
       (@Tropic.checked q14 q36 _ 11 rfl rfl) q116 :) :); have q119 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q118) :); have q120 := (Tropic.Step.cmp_link _ q45 _ _ q119 (Tropic.Step.cmp_link _ _ _ _ q103 q21) :);
       have q129 := (Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q14 q36 11 q30 11 rfl rfl) _ _ (Tropic.spot_intro q14 q36 10 q32 11 rfl rfl) q119 (Tropic.Step.cmp_link _ _ _ _ q103 q21) (Tropic.Mag.twoMark q14 q33) :);
       have q131 := (fun (q121 : Tropic.Cmp q14 q45 q27 q15) => have q126 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q36 2 q27 11 rfl rfl) _ _ (Tropic.spot_intro q14 q36 1 q15 11 rfl rfl) q121 q125
       (Tropic.Mag.twoMark q14 q33) :); have q127 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q36 2 q27 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q122 _ q126) (@Tropic.checked q14 q36 _ 11 rfl rfl) :);
       have q128 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q36 1 q15 11 rfl rfl) _ _ (Tropic.spot_intro q14 q36 11 q30 11 rfl rfl) q103 q21 q127 :); have q130 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q14 q36 10 q32 11 rfl rfl) _ _ (Tropic.spot_intro q14 q36 1 q15 11 rfl rfl) q78 q120 _ (Tropic.Mag.plus _ _ _ _ q128 _ q129) (@Tropic.checked q14 q36 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q130 :) :);
       have q133 := (Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q14 q36 2 q27 11 rfl rfl) _ _ (Tropic.spot_intro q14 q36 3 q25 11 rfl rfl) (Tropic.Step.cost_ub _ _ q131) q125 q132 :); have q134 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q14 q36 _ _ (Tropic.Mag.negUnit _ _ _ q46)) _ q133 :); have q170 := (fun (q75 : Tropic.Cmp q14 q45 q25 q11) => have q135 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q14 q36 _ q17 q11 _
       (Tropic.spot_intro q14 q36 5 q11 11 rfl rfl) q15 _ (Tropic.spot_intro q14 q36 1 q15 11 rfl rfl) (@And.left _ _ (@QS_cmp _)) q58 (@Tropic.Mag.rightMark q14 _ q33 q17 (@Tropic.Mag.rootMark q14 _))) _
       (@Tropic.Mag.weak q14 q36 _ q45 q25 _ (Tropic.spot_intro q14 q36 3 q25 11 rfl rfl) q11 _ (Tropic.spot_intro q14 q36 5 q11 11 rfl rfl) q75 (@Tropic.Step.cmp_link q14 q45 q27 q25 (Tropic.Step.cost_ub _ _ q131) q125) q132) :);
       have q136 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q36 2 q27 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q134 _ q135) (@Tropic.checked q14 q36 _ 11 rfl rfl) :); have q137 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q14 q36 1 q15 11 rfl rfl) _ _ (Tropic.spot_intro q14 q36 11 q30 11 rfl rfl) q103 q21 q136 :); have q138 := (Tropic.Mag.plus _ _ _ _ q137 _ (@Tropic.Mag.weak q14 q36 _ q45 q30 _
       (Tropic.spot_intro q14 q36 11 q30 11 rfl rfl) q32 _ (Tropic.spot_intro q14 q36 10 q32 11 rfl rfl) q119 (Tropic.Step.cmp_link _ _ _ _ q103 q21) q132) :); have q139 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q14 q36 10 q32 11 rfl rfl) _ _ (Tropic.spot_intro q14 q36 1 q15 11 rfl rfl) q78 q120 _ q138 (@Tropic.checked q14 q36 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q139 q168) :) :);
       have q171 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q14 q36 5 q11 11 rfl rfl) q170 :); have q175 := (Tropic.Step.cmp_link _ q45 _ _ (Tropic.Step.cost_ub _ _ q131) q125 :); have q177 := (fun
       (q74 : ¬Tropic.Cmp q14 q45 q25 q26) => have q172 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q14 q36 0 q26 11 rfl rfl) q74 :); have q173 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 5)) q171
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q172 :); have q174 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 q36 _ q25 _ (@Tropic.Lin.radd q14 q36 q26 _ (@Tropic.spot_intro q14 q36 0 q26 11 rfl rfl) q25 _
       (Tropic.spot_intro q14 q36 3 q25 11 rfl rfl) q11 _ (Tropic.spot_intro q14 q36 5 q11 11 rfl rfl) (@Tropic.Op.subRow q14 q11 q25))) _ q173 :); (Tropic.Lin.finish q14 q36 false q25 false (Tropic.Pack.spot (Nat.pow 11 3))
       (Tropic.spot_intro q14 q36 3 q25 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) q174 0 (@Tropic.checked q14 q36 _ 11 rfl rfl) q175 :) :); have q178 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q177) q175 :); have q179 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q73 q178 _ (@Tropic.Mag.plus q14 q36 _ _
       (@Tropic.Mag.plus q14 q36 _ _ (@Tropic.Mag.ofUnit q14 q36 _ _ (Tropic.Mag.negUnit _ _ _ q46)) _ (@Tropic.Mag.scaleLB q14 q36 _ q25 _ (Tropic.spot_intro q14 q36 2 q27 11 rfl rfl))) _ (@Tropic.Mag.plus q14 q36 _ _
       (@Tropic.Mag.weak q14 q36 _ q45 q27 _ (Tropic.spot_intro q14 q36 2 q27 11 rfl rfl) q25 _ (Tropic.spot_intro q14 q36 3 q25 11 rfl rfl) (Tropic.Step.cost_ub _ _ q131) q125 (Tropic.Mag.twoMark q14 (Scale.v G))) _
       (@Tropic.Mag.weak q14 q36 _ q45 q25 _ (Tropic.spot_intro q14 q36 3 q25 11 rfl rfl) q26 _ (Tropic.spot_intro q14 q36 0 q26 11 rfl rfl) (Classical.byContradiction q177) q175 (Tropic.Mag.twoMark q14 (Scale.v G)))))
       (@Tropic.checked q14 q36 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q179 :)
     exact Classical.byContradiction q180)
  · intro u
    change (d.Y {u} plus).Mild _
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4
     have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
     have q3 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q2
     have q4 := @instHFiniteProdObj _ _ qi2 q3
     have q5 := @testable_prod _ _ instTestableLevel instTestableJog
     have q6 := @testable_prod _ _ qi3 (@testable_prod _ _ instTestableThrow q5)
     have q7 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
     have q8 := @instNonemptyElProdObj _ _ instNonemptyElThrow q7
     have q9 := @instNonemptyElProdObj _ _ qi4 q8
     let q10 : (NSA.Obj.El Reads) := {u}
     let q11 := Deck.Y d q10 plus
     have q13 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q14 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 }
     let q15 := Q 100
     let q16 := Tropic.Step.zero q14
     have q18 := fun (q12 : Tropic.Good q14 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q14 true true q15) (Tropic.Op.ltNot q14 q16 q15) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q14 q15 true q12)
     let q19 := Scale.v locPrice
     let q20 := Tropic.Step.one q14
     have q21 := Tropic.Step.cmp_link q14 q19 q15 q20 (@And.right _ _ (@QS_cmp _)) q18
     let q22 := Scale.R.val (Scale.res G q19)
     let q24 := Tropic.Step.two q14
     let q26 := Tropic.Step.cost q14 q19
     let q27 := Ray.energy q11
     let q28 := Scale.R.val q27
     let q29 := Scale.R.val (Ray.energy (X z q10))
     let q30 := q29 - q28
     let q31 := q19 - q22
     let q32 := Q 506000000
     let q33 := q29 ^ 2
     let q34 : (Hy ℝ) := hnatCast (HFinset.card q10)
     let q35 := q34 + 1
     let q36 := Tropic.Op.pow q14 q35 2
     let q37 := Tropic.Op.pow q14 q35 1
     let q38 := q35 ^ 3
     let q39 : (Tropic.Basis q14) := { base := 29, env := Tropic.fork q14 8 (Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q26) fun h => Tropic.Step.cost q14 q22) (Tropic.fork q14 2 (fun h => q22) fun h => q19))
                                         (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => q20) fun h => q15) (Tropic.fork q14 6 (fun h => q28) (Tropic.fork q14 7 (fun h => q30) fun h => q31)))) (Tropic.fork q14 12 (Tropic.fork q14 10
       (Tropic.fork q14 9 (fun h => q32) fun h => Tropic.Step.cost q14 q32) (Tropic.fork q14 11 (fun h => Q 510000000) fun h => q29)) (Tropic.fork q14 14 (Tropic.fork q14 13 (fun h => q33) fun h => q35) (Tropic.fork q14 15 (fun h => q36)
       (Tropic.fork q14 16 (fun h => q37) fun h => q38)))) }
     have q40 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q14 q39 4 q20 29 rfl rfl)
     have q41 := Tropic.Mag.ofUnit _ _ q24 _ (Tropic.Mag.negUnit _ _ _ q40)
     have q44 := fun (q42 : Tropic.Good q14 false false q26) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q42)
     have q48 := @Iff.mp _ (¬Tropic.Cmp q14 q24 q15 q20) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q49 := Tropic.checked q14 q39 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 5))))) 29 rfl rfl
     have q51 := fun (q25 : Tropic.Cmp q14 q24 q26 q20) => have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q39 0 q26 29 rfl rfl) _ _ (Tropic.spot_intro q14 q39 4 q20 29 rfl rfl) q25 q44 (Tropic.Mag.rootMark q14 q24) :);
       have q46 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q14 _ 0 q26 29 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q41 _ q45) (@Tropic.checked q14 q39 _ 29 rfl rfl) :); have q47 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q14 q39 5 q15 29 rfl rfl) _ _ (Tropic.spot_intro q14 q39 4 q20 29 rfl rfl) (And.right (QS_cmp 100)) q18 q46 :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q39 4 q20 29 rfl rfl) _ _
       (Tropic.spot_intro q14 q39 5 q15 29 rfl rfl) q48 q21 _ q47 q49 :); (Tropic.Mag.finish _ _ q50 :)
     let q55 := Tropic.Mag.join q14 q22 (Scale.v G)
     have q56 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q14 q55)
     have q58 := Tropic.checked q14 q39 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 6))))) 29 rfl rfl
     let q61 := Tropic.Mag.join q14 (Tropic.Mag.join q14 (Tropic.Mag.join q14 q22 q15) q32) (Scale.v G)
     have q62 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q14 q61)
     have q65 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q14 q39 10 _ 29 rfl rfl) (@Tropic.Mag.rightMark q14 q61 _ q32 (@Tropic.Mag.leftMark q14 q61 _ _ (Tropic.Mag.rootMark q14 q61)))
     have q66 := @Nat.le_of_ble_eq_true (Nat.succ 100) 506000000 rfl
     have q67 := @Iff.mp _ (¬Tropic.Cmp q14 q15 q32 q20) (@Iff.refl _) (Q_gap q66)
     have q68 := Tropic.spot_intro q14 q39 10 (Tropic.Step.cost q14 q32) 29 rfl rfl
     have q69 := Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q14 q39 9 q32 29 rfl rfl) _ _ q68 (Tropic.Step.cost_lb q14 q32) (Tropic.Step.cmp_z _ _ _ _ q67) (Tropic.Mag.twoMark q14 q61)
     have q70 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q61 _ q40) _ (Tropic.Mag.plus _ _ _ _ q65 _ q69)
     have q71 := Tropic.checked q14 q39 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))))) 29 rfl rfl
     have q72 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q39 4 q20 29 rfl rfl) _ _ (Tropic.spot_intro q14 q39 9 q32 29 rfl rfl) q67 q21 _ q70 q71
     have q73 := Tropic.spot_intro q14 q39 11 (Q 510000000) 29 rfl rfl
     have q74 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 510000000 rfl
     have q75 := @Iff.mp _ (¬Tropic.Cmp q14 q32 (Q 510000000) q20) (@Iff.refl _) (Q_gap q74)
     have q76 := Tropic.Mag.weak _ _ _ _ _ _ q73 _ _ (Tropic.spot_intro q14 q39 4 q20 29 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q75) q62
     have q77 := Tropic.checked q14 q39 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 11))))) 29 rfl rfl
     have q78 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q39 4 q20 29 rfl rfl) _ _ q73 q75 q21 _ q76 q77
     have q80 := Tropic.Mag.ofUnit _ _ q61 _ (Tropic.Mag.negUnit _ _ _ q40)
     have q81 := Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q14 q39 0 q26 29 rfl rfl) _ _ (Tropic.spot_intro q14 q39 3 q19 29 rfl rfl) (Tropic.Step.cost_ub _ _ q51) q44 (Tropic.Mag.twoMark q14 q61)
     have q82 := Tropic.Step.cmp_link _ q24 _ _ (Tropic.Step.cost_ub _ _ q51) q44
     have q83 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q14 q61 _ q32 (@Tropic.Mag.leftMark q14 q61 _ _ (Tropic.Mag.rootMark q14 q61)))
     have q84 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q39 3 q19 29 rfl rfl) _ _ (Tropic.spot_intro q14 q39 4 q20 29 rfl rfl) (@And.left _ _ (QS_cmp 100)) q82 q83
     have q85 := Tropic.Mag.plus _ _ _ _ q80 _ (Tropic.Mag.plus _ _ _ _ q81 _ q84)
     have q86 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q39 0 q26 29 rfl rfl) _ q85 (@Tropic.checked q14 q39 _ 29 rfl rfl)
     have q87 := Tropic.Mag.marked q14 q39 q61 q19 (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.spot_intro q14 q39 0 q26 29 rfl rfl) q86
     have q88 := Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q14 q39 3 q19 29 rfl rfl) _ _ (Tropic.spot_intro q14 q39 0 q26 29 rfl rfl) (Tropic.Step.cost_lb q14 q19) q82 (Tropic.Mag.twoMark q14 q61)
     have q89 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q61 _ q40) _ (Tropic.Mag.plus _ _ _ _ q87 _ q88)
     have q95 := Tropic.Mag.ofUnit _ _ q55 _ (Tropic.Mag.negUnit _ _ _ q40)
     have q96 := Tropic.Mag.scaleLB _ _ q55 _ _ (Tropic.spot_intro q14 q39 0 q26 29 rfl rfl)
     have q97 := Tropic.Mag.plus q14 q39 q55 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) q95 (Tropic.Pack.spot (Nat.pow 29 0)) q96
     have q98 := Tropic.Mag.weak q14 q39 q55 q24 q26 (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.spot_intro q14 q39 0 q26 29 rfl rfl) q19 (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.spot_intro q14 q39 3 q19 29 rfl rfl)
       (Tropic.Step.cost_ub _ _ q51) q44 (Tropic.Mag.twoMark q14 q55)
     let q104 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q22 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))
     have q105 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q104 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q106 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q19 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14)))
     have q107 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q14) q106
     have q108 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q105 q107
     have q109 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 q19 q22) (Tropic.X.NF.atom q14 q19) (Tropic.X.NF.atom q14 q22) q108
     let q110 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q104
     let q112 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q104
     have q114 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q104 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q115 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q14) q106 q110 q112 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q14)) q106 q114 q107
     have q120 := Tropic.spot_intro q14 q39 1 (Tropic.Step.cost q14 q22) 29 rfl rfl
     let q121 := Tropic.Mag.join q14 q24 q22
     have q122 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q14 q121)
     have q130 := @energy _ qi1 _ _ _ _ qi2 qi3 qi4 pos _ _ base q10
     have q132 := fun (q129 : Tropic.Cmp q14 (Scale.R.val (Scale.res G q32)) q20 q30) => Iff.mp (@Iff.refl _) q130 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q129)
     let q135 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q28
     have q146 := Tropic.Op.aliasEq _ _ _ (Tropic.Op.powOne q14 q35)
     let q147 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q34 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))
     let q148 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q147
     let q149 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))
     have q150 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q14) q148 q149
     have q151 := Tropic.X.NF.add _ q34 q20 q35 _ _ _ (@Eq.refl (Hy ℝ) q35) (Tropic.X.NF.atom q14 q34) (Tropic.X.NF.one q14) q150
     have q152 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))
     have q153 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q152 rfl
     have q154 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q14) q147
     have q155 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q154 (@Eq.refl Bool true)
     have q156 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q14) q149 q148
     let q157 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) q149 q148
     have q158 := @Cash.Proof.mulR (Hy ℝ) (Tropic.X.NF.setup q14) q149 q148 q149 q149 q148 q157 q153 q155 q156
     have q159 := Tropic.X.NF.scale q14 q35 q37 q157 q157 0 1 0 0 (@Eq.refl Bool true) q146 q151 q158
     have q186 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q152 rfl
     have q187 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q188 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) q148
     have q189 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) q148 q149 (@Cash.Proof.z (Hy ℝ)
       (Tropic.X.NF.setup q14)) q148 q187 q188
     let q190 := Tropic.Op.sub q14 q34 q20
     let q191 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) q148
     have q192 := Tropic.X.NF.sub q14 q34 q20 q190 q148 q149 q191 (Tropic.Op.subRow q14 q34 q20) (Tropic.X.NF.atom q14 q34) (Tropic.X.NF.one q14) q189
     have q193 := @Iff.mp (q34 = 1) (Tropic.Good q14 false false q190) (Tropic.Op.eqSub q14 q34 q20) (reads_one u)
     have q194 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14)) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q195 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q194 q156
     let q199 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q29 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))
     let q200 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q199
     have q202 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q199 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q203 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q199
     have q205 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q14) q200
     let q206 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q28 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))
     have q207 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q206 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q208 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q207 q205
     have q209 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 q29 q28) (Tropic.X.NF.atom q14 q29) (Tropic.X.NF.atom q14 q28) q208
     let q210 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q206
     have q212 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q199 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q213 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) q210
     have q214 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q14) q200 q210 q203 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q14)) q210 q212 q213
     let q217 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q206
     have q219 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q206 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q220 := Tropic.X.NF.sub q14 q16 q28 q135 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q14)) q217 q210 (Tropic.Op.subRow q14 q16 q28) rfl (Tropic.X.NF.atom q14 q28) q207
     have q222 := Tropic.X.D.good q14 true q135 false q28 q217 (Tropic.X.NF.atom q14 q28) (@Iff.mp _ _ (@RTrop.le G _ q27) (@Ray.energy_nonneg G κ C _ q11))
     have q223 := Tropic.X.D.doneNeg q14 true q135 q217 q210 q222 q220 q219
     have q232 := fun (q1 : ¬Ray.Mild (price G) q11) => have q54 := (fun (q53 : Tropic.Cmp q14 q22 q28 q20) => q1 (@Iff.mpr _ _ (@RTrop.grow G _ q27 _) q53) :); have q57 := (Tropic.Mag.weak q14 q39 q55 (Scale.v G) q28 (Tropic.Pack.spot
       (Nat.pow 29 6)) (Tropic.spot_intro q14 q39 6 q28 29 rfl rfl) q20 (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.spot_intro q14 q39 4 q20 29 rfl rfl) (Tropic.X.G.upper _ _ _ (XRTrop.val G q27) rfl) (Tropic.Step.cmp_z _ _ _ _ q54) q56 :);
       have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q39 4 q20 29 rfl rfl) _ _ (Tropic.spot_intro q14 q39 6 q28 29 rfl rfl) q54 q21 _ q57 q58 :); have q63 := (Tropic.Mag.weak q14 q39 q61 (Scale.v G) q28
       (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.spot_intro q14 q39 6 q28 29 rfl rfl) q20 (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.spot_intro q14 q39 4 q20 29 rfl rfl) (Tropic.X.G.upper _ _ _ (XRTrop.val G q27) rfl)
       (Tropic.Step.cmp_z _ _ _ _ q54) q62 :); have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q39 4 q20 29 rfl rfl) _ _ (Tropic.spot_intro q14 q39 6 q28 29 rfl rfl) q54 q21 _ q63 q58 :);
       have q79 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q64 q72) q78 :); have q92 := (fun (q60 : ¬Tropic.Cmp q14 (Scale.v G) q19 q20) => have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q14 q39 4 q20 29 rfl rfl) _ _ (Tropic.spot_intro q14 q39 3 q19 29 rfl rfl) q60 q21 _ q89 (@Tropic.checked q14 q39 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q79 q90) :) :);
       have q93 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q19) (Classical.byContradiction q92) :); have q94 := (@Iff.mp _ (¬Tropic.Cmp q14 (Scale.v G) q20 q31) (@Iff.refl _) q93 :); have q103 := (fun
       (q52 : Tropic.Cmp q14 q24 q19 q31) => have q99 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q39 3 q19 29 rfl rfl) _ _ (Tropic.spot_intro q14 q39 8 q31 29 rfl rfl) q52 q82 (Tropic.Mag.twoMark q14 q55) :);
       have q100 := (Tropic.Mag.plus q14 q39 q55 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) q98 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 3)))) q99 :); have q101 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q39 8 q31 29 rfl rfl) _ _ (Tropic.spot_intro q14 q39 4 q20 29 rfl rfl) q94 (Tropic.Step.cmp_link _ _ _ _ q52 q82) _
       (Tropic.Mag.plus _ _ _ _ q97 _ q100) (@Tropic.checked q14 q39 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q59 q101) :) :); have q111 := (Tropic.X.D.small q14 false q19 false q31 (@Cash.Proof.node (Hy ℝ)
       (Tropic.X.NF.setup q14) q106 q110) q109 q103 :); have q118 := (fun (q23 : ¬Tropic.Cmp q14 q24 q19 q22) => have q113 := (Tropic.X.D.small q14 false q19 false q22 q112 (Tropic.X.NF.atom q14 q22) q23 :);
       have q116 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q113 q111 q115) (Tropic.X.NF.atom q14 q19) :); (Tropic.Step.cmp_link _ q24 _ _ (Tropic.Step.cost_ub _ _ q51) q44 q116 :) :);
       have q119 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q118) q82 :); have q123 := (Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q14 q39 2 q22 29 rfl rfl) _ _ q120 (Tropic.Step.cost_lb q14 q22) q119 q122 :);
       have q124 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q14 _ _ _ _ (@Tropic.spot_intro q14 _ 1 _ 29 rfl rfl) (@Tropic.Mag.rightMark q14 _ _ _ (@Tropic.Mag.rootMark q14 _))) _ q123 :); have q125 := (Tropic.Mag.plus _ _ _ _ q124 _
       (@Tropic.Mag.plus q14 q39 q121 _ (@Tropic.Mag.weak q14 q39 q121 q24 q26 _ (Tropic.spot_intro q14 q39 0 q26 29 rfl rfl) q19 _ (Tropic.spot_intro q14 q39 3 q19 29 rfl rfl) (Tropic.Step.cost_ub _ _ q51) q44 q122) _
       (@Tropic.Mag.weak q14 q39 q121 q24 q19 _ (Tropic.spot_intro q14 q39 3 q19 29 rfl rfl) q22 _ (Tropic.spot_intro q14 q39 2 q22 29 rfl rfl) (Classical.byContradiction q118) q82 q122)) :); have q126 := (Tropic.Mag.forceMark _ _ _ _ _
       (@Tropic.spot_intro q14 _ 0 _ 29 rfl rfl) _ q125 (@Tropic.checked q14 q39 _ 29 rfl rfl) :); have q127 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q39 5 q15 29 rfl rfl) _ _ (Tropic.spot_intro q14 q39 4 q20 29 rfl rfl)
       (And.right (QS_cmp 100)) q18 q126 :); have q128 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q39 4 q20 29 rfl rfl) _ _ (Tropic.spot_intro q14 q39 5 q15 29 rfl rfl) q48 q21 _ q127 q49 :); have q138 := (fun (q136 : @Eq
       (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q28) => Tropic.Step.cmp_z _ _ _ _ q54 (@Iff.mp _ _ (@Tropic.Op.eqZero q14 q28) q136) :); have q139 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 0 q27) (Iff.mpr (@Iff.refl _) q138) :);
       have q141 := (fun (q134 : ¬Tropic.Cmp q14 (Scale.v G) q20 q135) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q135) (@Iff.refl _) q139 (@Iff.mpr _ _ (@Iff.refl _) q134) :); have q198 := (fun (q142 : Tropic.Cmp q14 q24 q28 q29) =>
       have q144 := (Tropic.Step.cmp_link _ _ _ _ q142 (Tropic.Step.cmp_z _ _ _ _ q54) :); have q145 := (Tropic.Step.prod_nz q14 q29 q29 q33 (Tropic.Op.powTwo q14 q29) q144 q144 :); have q163 := (fun (q143 : ¬Tropic.Cmp q14 q24 q37 q35) =>
       have q160 := (Tropic.X.D.small q14 false q37 false q35 q157 q151 q143 :); have q161 := (Tropic.Step.prod_left _ _ _ _ (Tropic.Op.powSplit q14 q35 1 2) (Tropic.X.D.donePos _ _ _ _ q160 q159) :); (Tropic.Step.cmp_link q14 q19 q33 q38
       (@growth _ _ _ _ _ qi2 qi3 qi4 pos z q10) q145 q161 :) :); have q167 := (fun (q164 : Tropic.Good q14 false false q37) => have q165 := (Tropic.Step.prod_left _ _ _ _ (Tropic.Op.powSplit q14 q35 1 2) q164 :);
       (Tropic.Step.cmp_link q14 q19 q33 q38 (@growth _ _ _ _ _ qi2 qi3 qi4 pos z q10) q145 q165 :) :); have q169 := (Tropic.Mag.ofMul q14 q39 q29 (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.spot_intro q14 q39 12 q29 29 rfl rfl) q29
       (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.spot_intro q14 q39 12 q29 29 rfl rfl) q33 (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.spot_intro q14 q39 13 q33 29 rfl rfl) (Tropic.Op.powTwo q14 q29) q145 :);
       have q170 := (Tropic.Mag.negUnit q14 q39 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13)))) q169 :);
       have q171 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q163) q167 :); have q172 := (Tropic.Step.prod_nz q14 q35 q35 q36 (Tropic.Op.powTwo q14 q35) q171 q171 :); have q173 := (Tropic.Mag.ofMul q14 q39 q35
       (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.spot_intro q14 q39 14 q35 29 rfl rfl) q35 (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.spot_intro q14 q39 14 q35 29 rfl rfl) q36 (Tropic.Pack.spot (Nat.pow 29 15))
       (Tropic.spot_intro q14 q39 15 q36 29 rfl rfl) (Tropic.Op.powTwo q14 q35) q172 :); have q174 := (Tropic.Mag.ofUnit q14 q39 q121 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot (Nat.pow 29 14)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15)))) q173 :); have q175 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q121 _ q170) _ q174 :); have q176 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q39 q121 _
       (@Tropic.Mag.ofUnit q14 q39 q121 _ (Tropic.Mag.negUnit _ _ _ q40)) _ (@Tropic.Mag.strong q14 q39 q121 q22 q20 _ (Tropic.spot_intro q14 q39 4 q20 29 rfl rfl) q28 _ (Tropic.spot_intro q14 q39 6 q28 29 rfl rfl) q54 q21)) _ q175 :);
       have q177 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q39 13 q33 29 rfl rfl) _ _ (Tropic.spot_intro q14 q39 17 q38 29 rfl rfl) (@growth _ _ _ _ _ qi2 qi3 qi4 pos z q10) q145 q126 :); have q178 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q14 q39 q121 _ (@Tropic.Mag.ofMul q14 q39 q37 _ (@Tropic.spot_intro q14 q39 16 q37 29 rfl rfl) q36 _ (Tropic.spot_intro q14 q39 15 q36 29 rfl rfl) q38 _ (@Tropic.spot_intro q14 q39 17 q38 29 rfl rfl)
       (Tropic.Op.powSplit q14 q35 1 2) (@Tropic.Step.cmp_link q14 q19 q33 q38 (@growth _ _ _ _ _ qi2 qi3 qi4 pos z q10) q145))) _ q177 :); have q179 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q39 16 q37 29 rfl rfl) _ _
       (Tropic.spot_intro q14 q39 14 q35 29 rfl rfl) (Classical.byContradiction q163) q167 q122 :); have q184 := (fun (q168 : Tropic.Cmp q14 q24 q35 q20) => have q180 := (Tropic.Mag.plus _ _ _ _ q179 _ (@Tropic.Mag.plus q14 q39 q121 _
       (@Tropic.Mag.times q14 q39 q121 _ (@Tropic.Mag.weak q14 q39 q121 q24 q28 _ (Tropic.spot_intro q14 q39 6 q28 29 rfl rfl) q29 _ (Tropic.spot_intro q14 q39 12 q29 29 rfl rfl) q142 (Tropic.Step.cmp_z _ _ _ _ q54) q122) 2) _
       (@Tropic.Mag.times q14 q39 q121 _ (@Tropic.Mag.weak q14 q39 q121 q24 q35 _ (Tropic.spot_intro q14 q39 14 q35 29 rfl rfl) q20 _ (Tropic.spot_intro q14 q39 4 q20 29 rfl rfl) q168 q171 q122) 3)) :);
       have q181 := (Tropic.Mag.plus _ _ _ _ q176 _ (Tropic.Mag.plus _ _ _ _ q178 _ q180) :); have q182 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q39 4 q20 29 rfl rfl) _ _
       (Tropic.spot_intro q14 q39 6 q28 29 rfl rfl) q54 q21 _ q181 (@Tropic.checked q14 q39 _ 29 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q128 q182) :) :);
       have q185 := (Tropic.X.D.small _ false _ false q20 _ (Tropic.X.NF.one q14) q184 :); have q196 := (Tropic.X.D.plus q14 false q35 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q14))) q191 q157 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q185 q186) (Tropic.X.D.good _ _ q35 _ _ _ q192 q193) q195 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q163) q167
       (Tropic.X.D.donePos _ _ _ _ q196 q151) :) :); have q201 := (Tropic.X.D.small q14 true q28 true q29 q200 (Tropic.X.NF.atom q14 q29) q198 :); have q204 := (Tropic.X.D.negate q14 true q28 q200 q203 q201 q202 :); have q225 := (fun
       (q133 : ¬Tropic.Promo q14 false q28 q30) => have q211 := (Tropic.X.D.lack q14 q28 false q30 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) q200 q210) q209 q133 :); have q215 := (Tropic.X.D.plus q14 true q28 q203 (@Cash.Proof.node
       (Hy ℝ) (Tropic.X.NF.setup q14) q200 q210) q210 q204 q211 q214 :); have q216 := (Tropic.X.D.doneNeg _ _ _ _ _ q215 (Tropic.X.NF.atom q14 q28) q207 :); have q218 := (Tropic.X.D.good q14 true q135 true q28 q217
       (Tropic.X.NF.atom q14 q28) q216 :); have q221 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q218 q219) q220 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q141) q21
       (Tropic.Step.sign_zero _ _ q221 q223) :) :); have q226 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q225) :); have q227 := (Tropic.Step.cmp_link _ q24 _ _ q226 (Tropic.Step.cmp_z _ _ _ _ q54) :);
       have q228 := (Tropic.Mag.strong _ _ q121 _ _ _ (Tropic.spot_intro q14 q39 7 q30 29 rfl rfl) _ _ (Tropic.spot_intro q14 q39 4 q20 29 rfl rfl) q132 q227 :); have q229 := (Tropic.Mag.weak _ _ _ q24 _ _
       (Tropic.spot_intro q14 q39 6 q28 29 rfl rfl) _ _ (Tropic.spot_intro q14 q39 7 q30 29 rfl rfl) q226 (Tropic.Step.cmp_z _ _ _ _ q54) q122 :); have q230 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q14 q39 4 q20 29 rfl rfl) _ _ (Tropic.spot_intro q14 q39 6 q28 29 rfl rfl) q54 q21 _ (Tropic.Mag.plus _ _ _ _ q228 _ q229) (@Tropic.checked q14 q39 _ 29 rfl (@Eq.refl Bool true)) :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q128 q230) :)
     exact Classical.byContradiction q232)
  · intro r
    rw [Ray.near_zero,Gain.energy]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4
     have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
     have q3 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q2
     have q4 := @instHFiniteProdObj _ _ qi2 q3
     have q5 := @testable_prod _ _ instTestableLevel instTestableJog
     have q6 := @testable_prod _ _ qi3 (@testable_prod _ _ instTestableThrow q5)
     have q7 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
     have q8 := @instNonemptyElProdObj _ _ instNonemptyElThrow q7
     have q9 := @instNonemptyElProdObj _ _ qi4 q8
     let q10 := Ray.energy (Deck.Y d r plus)
     let q11 := cash Player.pool G ^ 2 * q10
     have q12 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 509000000 rfl
     have q13 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q14 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 }
     let q15 := Q 506000000
     let q16 := Q 509000000
     let q17 := Tropic.Step.one q14
     have q18 := @Iff.mp _ (¬Tropic.Cmp q14 q15 q16 q17) (@Iff.refl _) (Q_gap q12)
     have q19 := Tropic.Step.cmp_link q14 (Scale.v polish) q16 q17 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q18)
     let q20 := Q 505000000
     have q21 := @Nat.le_of_ble_eq_true (Nat.succ 100) 505000000 rfl
     let q22 := Q 100
     have q23 := @Iff.mp _ (¬Tropic.Cmp q14 q22 q20 q17) (@Iff.refl _) (Q_gap q21)
     let q24 := Scale.R.val (Scale.res G q20)
     let q25 := Tropic.Step.cost q14 q24
     let q26 := Scale.R.val (Ray.energy (X z r))
     let q27 := Scale.R.val q10
     let q28 := q26 - q27
     let q29 := Player.pool.val
     let q30 := Scale.R.val (Scale.res G q29)
     let q31 := Scale.R.val (cash Player.pool G) ^ 2
     let q32 := Scale.R.val (cash Player.pool G ^ 2) * q27
     let q33 : (Hy ℝ) := hnatCast N
     let q34 := q33⁻¹
     let q35 := Scale.R.val (Scale.res G q15)
     let q36 := Tropic.Step.cost q14 q35
     let q37 := q20 - q24
     let q38 := Scale.v locPrice
     let q39 := Tropic.Step.cost q14 q38
     let q40 := q26 ^ 2
     let q41 : (Hy ℝ) := hnatCast (HFinset.card r)
     let q42 := q41 + 1
     let q43 := Tropic.Op.pow q14 q42 2
     let q44 := Tropic.Op.pow q14 q42 1
     let q45 := q42 ^ 3
     let q46 := q15 - q35
     let q47 := q29 - q30
     let q48 := Tropic.Step.cost q14 (Scale.v polish)
     let q49 : (Tropic.Basis q14) := { base := 97, env := Tropic.fork q14 16 (Tropic.fork q14 7 (Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q25) fun h => q24) (Tropic.fork q14 2 (fun h => Tropic.Step.cost q14 q20)
                                         fun h => q20)) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => q17) fun h => q28) (Tropic.fork q14 6 (fun h => q30) fun h => q31))) (Tropic.fork q14 11 (Tropic.fork q14 9 (Tropic.fork q14 8 (fun h =>
                                         q27) fun h => q32) (Tropic.fork q14 10 (fun h => q33) fun h => q34)) (Tropic.fork q14 13 (Tropic.fork q14 12 (fun h => q15) fun h => q35) (Tropic.fork q14 14 (fun h => q29) (Tropic.fork q14 15
                                         (fun h => q36) fun h => Q 510000000))))) (Tropic.fork q14 24 (Tropic.fork q14 20 (Tropic.fork q14 18 (Tropic.fork q14 17 (fun h => q37) fun h => Tropic.Step.cost q14 q15) (Tropic.fork q14 19
       (fun h => q16) fun h => Tropic.Step.cost q14 q16)) (Tropic.fork q14 22 (Tropic.fork q14 21 (fun h => q39) fun h => q38) (Tropic.fork q14 23 (fun h => q26) fun h => q40))) (Tropic.fork q14 28 (Tropic.fork q14 26 (Tropic.fork q14 25
       (fun h => q42) fun h => q43) (Tropic.fork q14 27 (fun h => q44) fun h => q45)) (Tropic.fork q14 30 (Tropic.fork q14 29 (fun h => q22) fun h => q46) (Tropic.fork q14 31 (fun h => q47) (Tropic.fork q14 32 (fun h => q48) fun h =>
       Scale.v polish))))) }
     have q50 := Tropic.spot_intro q14 q49 2 (Tropic.Step.cost q14 q20) 97 rfl rfl
     let q51 := Tropic.Mag.join q14 (Tropic.Mag.join q14 q22 q35) q20
     let q52 := Tropic.Step.two q14
     have q53 := Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q14 q49 3 q20 97 rfl rfl) _ _ q50 (Tropic.Step.cost_lb q14 q20) (Tropic.Step.cmp_z _ _ _ _ q23) (Tropic.Mag.twoMark q14 q51)
     have q54 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q14 _ _ _ _ (@Tropic.spot_intro q14 _ 2 _ 97 rfl rfl) (@Tropic.Mag.rightMark q14 _ _ _ (@Tropic.Mag.rootMark q14 _))) _ q53
     have q55 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 _ _ _ (@Tropic.Mag.ofOne q14 _ _ (@Tropic.spot_intro q14 _ 4 q17 97 rfl rfl))) _ q54
     have q56 := Tropic.checked q14 q49 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 4)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 3))))))) 97 rfl rfl
     have q57 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 3 q20 97 rfl rfl) q23 q19 _ q55 q56
     have q60 := fun (q58 : Tropic.Cmp q14 q35 q17 q28) => Iff.mp (@Iff.refl _) (@energy _ qi1 _ _ _ _ qi2 qi3 qi4 pos _ _ base r) (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q58)
     let q63 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q27
     have q79 := Tropic.spot_intro q14 q49 16 (Q 510000000) 97 rfl rfl
     have q80 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
     have q81 := @Iff.mp _ (¬Tropic.Cmp q14 q16 (Q 510000000) q17) (@Iff.refl _) (Q_gap q80)
     let q82 := Tropic.Mag.join q14 (Tropic.Mag.join q14 (Tropic.Mag.join q14 (Tropic.Mag.join q14 (Tropic.Mag.join q14 q52 q22) q20) q15) q16) (Scale.v G)
     have q83 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q14 q82)
     have q84 := Tropic.Mag.weak _ _ _ _ _ _ q79 _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q81) q83
     have q85 := @Iff.mp _ (¬Tropic.Cmp q14 q52 (Q 510000000) q17) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q86 := Tropic.checked q14 q49 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 4)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 97 16))))) 97 rfl rfl
     have q87 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) _ _ q79 q85 q19 _ q84 q86
     have q88 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl)
     have q89 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q14 q82 _ q15 (@Tropic.Mag.leftMark q14 q82 _ q16 (@Tropic.Mag.leftMark q14 q82 _ _ (Tropic.Mag.rootMark q14 q82))))
     have q90 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q14 q82 _ q15 (@Tropic.Mag.leftMark q14 q82 _ q16 (@Tropic.Mag.leftMark q14 q82 _ _ (Tropic.Mag.rootMark q14 q82))))
     have q91 := Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q14 q49 3 q20 97 rfl rfl) _ _ q50 (Tropic.Step.cost_lb q14 q20) (Tropic.Step.cmp_z _ _ _ _ q23) (Tropic.Mag.leftMark _ _ _ _ q90)
     have q92 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q50 q89) _ q91
     have q93 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q82 _ q88) _ q92
     have q94 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 3 q20 97 rfl rfl) q23 q19 _ q93 q56
     have q95 := Tropic.spot_intro q14 q49 18 (Tropic.Step.cost q14 q15) 97 rfl rfl
     have q96 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q14 q82 _ q16 (@Tropic.Mag.leftMark q14 q82 _ _ (Tropic.Mag.rootMark q14 q82)))
     have q97 := @Nat.le_of_ble_eq_true (Nat.succ 505000000) 506000000 rfl
     have q98 := @Iff.mp _ (¬Tropic.Cmp q14 q20 q15 q17) (@Iff.refl _) (Q_gap q97)
     have q99 := Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q14 q49 12 q15 97 rfl rfl) _ _ q95 (Tropic.Step.cost_lb q14 q15) (Tropic.Step.cmp_z _ _ _ _ q98) (Tropic.Mag.leftMark _ _ _ _ q90)
     have q100 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q95 q96) _ q99
     have q101 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q82 _ q88) _ q100
     have q102 := Tropic.checked q14 q49 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 4)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 18))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 12))))))) 97 rfl rfl
     have q103 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 12 q15 97 rfl rfl) q98 q19 _ q101 q102
     have q104 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q87 q94) q103
     have q105 := Tropic.spot_intro q14 q49 20 (Tropic.Step.cost q14 q16) 97 rfl rfl
     have q106 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q14 q82 _ _ (Tropic.Mag.rootMark q14 q82))
     have q107 := Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q14 q49 19 q16 97 rfl rfl) _ _ q105 (Tropic.Step.cost_lb q14 q16) (Tropic.Step.cmp_z _ _ _ _ q18) (Tropic.Mag.leftMark _ _ _ _ q90)
     have q108 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q105 q106) _ q107
     have q109 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q82 _ q88) _ q108
     have q110 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 19 q16 97 rfl rfl) q18 q19 _ q109 (@Tropic.checked q14 q49 _ 97 rfl rfl)
     have q111 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q104 q110) (@Tropic.Mag.forceOut q14 q49 q82 q16 q17 _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) _ _ q79 q81 q19 _ q84 q86)
     have q113 := Tropic.Mag.rootMark q14 (Tropic.Mag.join q14 (Tropic.Mag.join q14 (Tropic.Mag.join q14 q52 q15) q16) (Scale.v G))
     have q114 := Tropic.Mag.weak _ _ _ _ _ _ q79 _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q81) (Tropic.Mag.rightMark _ _ _ _ q113)
     have q115 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) _ _ q79 q85 q19 _ q114 q86
     have q116 := Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q14 q49 19 q16 97 rfl rfl) _ _ q105 (Tropic.Step.cost_lb q14 q16) (Tropic.Step.cmp_z _ _ _ _ q18) (@Tropic.Mag.leftMark q14 _ q52 q15 (@Tropic.Mag.leftMark q14 _ _ q16
       (@Tropic.Mag.leftMark q14 _ _ _ q113)))
     have q117 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q14 q49 _ q16 _ q105 (@Tropic.Mag.rightMark q14 _ _ q16 (@Tropic.Mag.leftMark q14 _ _ _ q113))) _ q116
     have q118 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q49 _ _ q88) _ q117
     have q119 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 19 q16 97 rfl rfl) q18 q19 _ q118 (@Tropic.checked q14 q49 _ 97 rfl rfl)
     have q120 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q115 q119) (@Tropic.Mag.forceOut q14 q49 _ q16 q17 _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) _ _ q79 q81 q19 _ q114 q86)
     have q121 := Tropic.Mag.marked _ _ _ _ _ q95 (@Tropic.Mag.rightMark q14 _ q52 q15 (@Tropic.Mag.leftMark q14 _ _ q16 (@Tropic.Mag.leftMark q14 _ _ _ q113)))
     have q122 := Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q14 q49 12 q15 97 rfl rfl) _ _ q95 (Tropic.Step.cost_lb q14 q15) (Tropic.Step.cmp_z _ _ _ _ q98) (@Tropic.Mag.leftMark q14 _ q52 q15 (@Tropic.Mag.leftMark q14 _ _ q16
       (@Tropic.Mag.leftMark q14 _ _ _ q113)))
     have q123 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q49 _ _ q88) _ (Tropic.Mag.plus _ _ _ _ q121 _ q122)
     have q126 := fun (q112 : ¬Tropic.Cmp q14 (Scale.v G) q15 q17) => have q124 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 12 q15 97 rfl rfl) q112 q19 _ q123 q102 :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q120 q124) :)
     have q127 := Tropic.Op.impApp _ _ (@Scale.res_approx G q15) (Classical.byContradiction q126)
     have q128 := @Iff.mp _ (¬Tropic.Cmp q14 (Scale.v G) q17 q46) (@Iff.refl _) q127
     have q131 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))
     have q132 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q131 rfl
     have q133 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q134 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))
     have q135 := Tropic.X.NF.scale q14 q17 2 q134 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) 0 2 1 0 rfl (Tropic.Op.castRow q14 2) (Tropic.X.NF.one q14) q132
     have q138 := fun (q136 : ¬Tropic.Good q14 true false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q14 2) (Tropic.Step.sign_cover _ _ q136)
     have q139 := Tropic.X.D.good _ _ q17 _ _ _ q135 (Classical.byContradiction q138)
     have q140 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q131 rfl
     have q141 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q139 q140) (Tropic.X.NF.one q14)
     have q142 := Tropic.X.D.good _ _ q42 _ q17 _ (Tropic.X.NF.one q14) q141
     let q143 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q41 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))
     let q144 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q143
     have q145 := Tropic.X.D.good q14 true q42 false q41 q144 (Tropic.X.NF.atom q14 q41) (trop_hnatCast (HFinset.card r))
     have q146 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q14) q134 q144
     have q147 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q14) q144 q134
     have q148 := Tropic.X.NF.add _ q41 q17 q42 _ _ _ (@Eq.refl (Hy ℝ) q42) (Tropic.X.NF.atom q14 q41) (Tropic.X.NF.one q14) q147
     have q149 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q142 q145 q146) q148
     have q150 := fun (q130 : ¬Tropic.Good q14 true false q42) => q130 q149
     let q151 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) q134 q144
     have q152 := Tropic.X.D.good _ _ q44 _ _ q151 q148 (Classical.byContradiction q150)
     have q153 := Tropic.Op.aliasEq _ _ _ (Tropic.Op.powOne q14 q42)
     have q154 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q131 rfl
     have q155 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q14) q143
     have q156 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q155 rfl
     have q157 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q154 q156 q146
     have q158 := Tropic.X.NF.scale q14 q42 q44 q151 q151 0 1 0 0 (@Eq.refl Bool true) q153 q148 q157
     have q160 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q14 q49 _ q20 _ q50 (@Tropic.Mag.rightMark q14 _ q22 q20 (@Tropic.Mag.rootMark q14 _))) _ (@Tropic.Mag.weak q14 q49 _ q52 q20 _
       (Tropic.spot_intro q14 q49 3 q20 97 rfl rfl) _ _ q50 (Tropic.Step.cost_lb q14 q20) (Tropic.Step.cmp_z _ _ _ _ q23) (@Tropic.Mag.twoMark q14 _))
     have q161 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q49 _ _ q88) _ q160
     have q162 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 3 q20 97 rfl rfl) q23 q19 _ q161 q56
     let q167 := Tropic.Mag.join q14 q22 q20
     have q172 := Tropic.Mag.ofUnit _ _ q52 _ (Tropic.Mag.negUnit _ _ _ q88)
     have q175 := fun (q173 : Tropic.Good q14 false false q25) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q173)
     let q181 := Tropic.Step.zero q14
     have q183 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) _ _ q79 q85 q19 _ (@Tropic.Mag.weak q14 q49 _ _ _ _ q79 q17 _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) (@tall _ qi1)
       (Tropic.Step.cmp_z _ _ _ _ q81) (@Tropic.Mag.rightMark q14 _ q52 _ (@Tropic.Mag.rootMark q14 _))) q86
     let q185 := Tropic.Mag.join q14 (Tropic.Mag.join q14 (Tropic.Mag.join q14 (Tropic.Mag.join q14 q52 q20) q15) q16) (Scale.v G)
     have q186 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q14 q185)
     have q187 := Tropic.Mag.weak _ _ _ _ _ _ q79 _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q81) q186
     have q188 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) _ _ q79 q85 q19 _ q187 q86
     have q189 := Tropic.Mag.marked _ _ _ _ _ q95 (@Tropic.Mag.rightMark q14 q185 _ q15 (@Tropic.Mag.leftMark q14 q185 _ q16 (@Tropic.Mag.leftMark q14 q185 _ _ (Tropic.Mag.rootMark q14 q185))))
     have q190 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q14 q185 _ q15 (@Tropic.Mag.leftMark q14 q185 _ q16 (@Tropic.Mag.leftMark q14 q185 _ _ (Tropic.Mag.rootMark q14 q185))))
     have q191 := Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q14 q49 12 q15 97 rfl rfl) _ _ q95 (Tropic.Step.cost_lb q14 q15) (Tropic.Step.cmp_z _ _ _ _ q98) q190
     have q192 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q185 _ q88) _ (Tropic.Mag.plus _ _ _ _ q189 _ q191)
     have q193 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 12 q15 97 rfl rfl) q98 q19 _ q192 q102
     have q194 := Tropic.Mag.marked _ _ _ _ _ q105 (@Tropic.Mag.rightMark q14 q185 _ q16 (@Tropic.Mag.leftMark q14 q185 _ _ (Tropic.Mag.rootMark q14 q185)))
     have q195 := Tropic.Mag.plus _ _ _ _ q194 _ (@Tropic.Mag.weak q14 q49 q185 q52 q16 _ (Tropic.spot_intro q14 q49 19 q16 97 rfl rfl) _ _ q105 (Tropic.Step.cost_lb q14 q16) (Tropic.Step.cmp_z _ _ _ _ q18) q190)
     have q196 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q185 _ q88) _ q195
     have q197 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 19 q16 97 rfl rfl) q18 q19 _ q196 (@Tropic.checked q14 q49 _ 97 rfl (@Eq.refl Bool true))
     have q198 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q188 q193) q197
     have q199 := Tropic.Mag.joinOut _ _ _ _ q198 (@Tropic.Mag.forceOut q14 q49 q185 q16 q17 _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) _ _ q79 q81 q19 _ q187 q86)
     have q200 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q14 q185 _ q15 (@Tropic.Mag.leftMark q14 q185 _ q16 (@Tropic.Mag.leftMark q14 q185 _ _ (Tropic.Mag.rootMark q14 q185))))
     have q201 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q50 q200) _ (@Tropic.Mag.weak q14 q49 q185 q52 q20 _ (Tropic.spot_intro q14 q49 3 q20 97 rfl rfl) _ _ q50 (Tropic.Step.cost_lb q14 q20)
       (Tropic.Step.cmp_z _ _ _ _ q23) q190)
     have q202 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q185 _ q88) _ q201
     have q205 := fun (q184 : ¬Tropic.Cmp q14 (Scale.v G) q20 q17) => have q203 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 3 q20 97 rfl rfl) q184 q19 _ q202 q56 :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q199 q203) :)
     have q206 := Tropic.Op.impApp _ _ (@Scale.res_approx G q20) (Classical.byContradiction q205)
     have q207 := @Iff.mp _ (¬Tropic.Cmp q14 (Scale.v G) q17 q37) (@Iff.refl _) q206
     let q209 := Tropic.Mag.join q14 q52 (Scale.v G)
     have q210 := Tropic.Mag.strong _ _ q209 _ _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 3 q20 97 rfl rfl) q23 q19
     have q211 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q14 q209)
     have q215 := fun (q182 : Tropic.Promo q14 true q20 q37) => have q208 := (Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.promo_cmp _ _ _ _ q182) (Tropic.Step.cmp_z _ _ _ _ q23) :); have q212 := (Tropic.Mag.weak _ _ _ q52 _ _
       (Tropic.spot_intro q14 q49 3 q20 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 17 q37 97 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q182) (Tropic.Step.cmp_z _ _ _ _ q23) q211 :); have q213 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q14 q49 17 q37 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) q207 q208 _ (Tropic.Mag.plus _ _ _ _ q210 _ q212) (@Tropic.checked q14 q49 _ 97 rfl (@Eq.refl Bool true)) :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q183 q213) :)
     let q216 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q24 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))
     have q217 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q216 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q218 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q20 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))
     let q219 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q218
     have q220 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) q219
     have q221 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q217 q220
     have q222 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 q20 q24) (Tropic.X.NF.atom q14 q20) (Tropic.X.NF.atom q14 q24) q221
     let q223 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q216
     let q224 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) q223 q219
     have q225 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q218 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q226 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q14))
     have q227 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q217 q225 q226
     have q228 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q14 q20 true q37 q224 q222 q215) q227
     have q229 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q216 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q231 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q218
     have q232 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) q231
     have q233 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q217 q232
     have q235 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q218 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q238 := fun (q180 : ¬Tropic.Promo q14 true q20 q24) => have q230 := (Tropic.X.D.lack q14 q20 true q24 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q216) (Tropic.X.NF.atom q14 q24) q180 :);
       have q234 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q230 q229) q228 q233 :); have q236 := (Tropic.X.D.doneNeg _ _ _ _ _ q234 (Tropic.X.NF.atom q14 q20) q235 :);
       (@Iff.mp (0 < q20) (¬Tropic.Good q14 true true q20) (Tropic.Op.ltNot q14 q181 q20) (@And.left _ _ (@Q_large _)) q236 :)
     have q239 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q238)
     have q240 := Tropic.Step.cmp_link _ q52 _ _ q239 (Tropic.Step.cmp_z _ _ _ _ q23)
     have q241 := Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q14 q49 1 q24 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 0 q25 97 rfl rfl) (Tropic.Step.cost_lb q14 q24) q240 (Tropic.Mag.rootMark q14 q52)
     have q242 := Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q14 q49 3 q20 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 1 q24 97 rfl rfl) q239 (Tropic.Step.cmp_z _ _ _ _ q23) (Tropic.Mag.rootMark q14 q52)
     have q244 := @Iff.mp _ (¬Tropic.Cmp q14 q52 q20 q17) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q245 := Tropic.checked q14 q49 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 4))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 1))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 3))))))) 97 rfl rfl
     have q247 := fun (q171 : Tropic.Cmp q14 q52 q25 q17) => have q176 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q49 0 q25 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) q171 q175 (Tropic.Mag.rootMark q14 q52) :);
       have q177 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q49 0 q25 97 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q172 _ q176) (@Tropic.checked q14 q49 _ 97 rfl (@Eq.refl Bool true)) :);
       have q178 := (Tropic.Mag.marked q14 q49 q52 q24 (Tropic.Pack.spot (Nat.pow 97 0)) (Tropic.spot_intro q14 q49 0 q25 97 rfl rfl) q177 :); have q179 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q52 _ q88) _ q178 :);
       have q243 := (Tropic.Mag.plus _ _ _ _ q179 _ (Tropic.Mag.plus _ _ _ _ q241 _ q242) :); have q246 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) _ _
       (Tropic.spot_intro q14 q49 3 q20 97 rfl rfl) q244 q19 _ q243 q245 :); (Tropic.Mag.finish _ _ q246 :)
     have q248 := Tropic.Mag.weak q14 q49 q167 q52 q25 (Tropic.Pack.spot (Nat.pow 97 0)) (Tropic.spot_intro q14 q49 0 q25 97 rfl rfl) q24 (Tropic.Pack.spot (Nat.pow 97 1)) (Tropic.spot_intro q14 q49 1 q24 97 rfl rfl)
       (Tropic.Step.cost_ub _ _ q247) q175 (Tropic.Mag.twoMark q14 q167)
     have q249 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q14 q167)
     have q250 := Tropic.Mag.plus _ _ _ _ q248 _ (Tropic.Mag.marked _ _ _ _ _ q50 q249)
     have q258 := fun (q254 : Tropic.Promo q14 false q24 q37) => have q255 := (Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.promo_cmp _ _ _ _ q254) q240 :); have q256 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q14 q49 17 q37 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) q207 q255 _ (@Tropic.Mag.plus q14 q49 q209 _ (@Tropic.Mag.plus q14 q49 q209 _ (@Tropic.Mag.ofUnit q14 q49 q209 _
       (Tropic.Mag.negUnit _ _ _ q88)) _ (@Tropic.Mag.scaleLB q14 q49 q209 q24 _ (Tropic.spot_intro q14 q49 0 q25 97 rfl rfl))) _ (@Tropic.Mag.plus q14 q49 q209 _ (@Tropic.Mag.weak q14 q49 q209 q52 q25 _
       (Tropic.spot_intro q14 q49 0 q25 97 rfl rfl) q24 _ (Tropic.spot_intro q14 q49 1 q24 97 rfl rfl) (Tropic.Step.cost_ub _ _ q247) q175 q211) _ (@Tropic.Mag.weak q14 q49 q209 q52 q24 _ (Tropic.spot_intro q14 q49 1 q24 97 rfl rfl) q37 _
       (Tropic.spot_intro q14 q49 17 q37 97 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q254) q240 q211))) (@Tropic.checked q14 q49 _ 97 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q183 q256) :)
     have q259 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q14) q223
     have q260 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q14) q223 q219 q231 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q14)) q223 q235 q259
     have q264 := fun (q251 : ¬Tropic.Cmp q14 q52 q24 q20) => have q252 := (Tropic.X.D.small q14 true q24 true q20 q219 (Tropic.X.NF.atom q14 q20) q251 :); have q253 := (Tropic.X.D.negate q14 true q24 q219 q231 q252 q225 :);
       have q261 := (Tropic.X.D.plus q14 true q24 q231 q224 q223 q253 (Tropic.X.D.lack _ _ _ _ _ q222 q258) q260 :); have q262 := (Tropic.X.D.doneNeg _ _ _ _ _ q261 (Tropic.X.NF.atom q14 q24) q217 :);
       (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q238) q262 :)
     have q265 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q49 1 q24 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 3 q20 97 rfl rfl) (Classical.byContradiction q264) q240 (Tropic.Mag.twoMark q14 q167)
     have q266 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q14 q49 q167 q52 q20 _ (Tropic.spot_intro q14 q49 3 q20 97 rfl rfl) _ _ q50 (Tropic.Step.cost_lb q14 q20) (Tropic.Step.cmp_z _ _ _ _ q23) (Tropic.Mag.twoMark q14 q167)) _ q265
     have q267 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q49 0 q25 97 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q250 _ q266) (@Tropic.checked q14 q49 _ 97 rfl (@Eq.refl Bool true))
     have q274 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q275 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q143 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q276 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q274 q275 q226
     have q277 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q278 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q143 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q279 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q277 q278 q226
     have q288 := Tropic.Mag.ofUnit _ _ q167 _ (Tropic.Mag.negUnit _ _ _ q88)
     have q292 := fun (q290 : Tropic.Good q14 false false q22) => @Iff.mp (0 < q22) (¬Tropic.Good q14 true true q22) (Tropic.Op.ltNot q14 q181 q22) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q14 q22 true q290)
     have q295 := fun (q293 : Tropic.Good q14 false false q39) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q293)
     have q299 := @Iff.mp _ (¬Tropic.Cmp q14 q52 q22 q17) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q300 := Tropic.checked q14 q49 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 29)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 4)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 97 29))))) 97 rfl rfl
     have q302 := fun (q289 : Tropic.Cmp q14 q52 q39 q17) => have q296 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q49 21 q39 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) q289 q295
       (Tropic.Mag.rootMark q14 q52) :); have q297 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q49 21 q39 97 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q172 _ q296) (@Tropic.checked q14 q49 _ 97 rfl (@Eq.refl Bool true)) :);
       have q298 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q49 29 q22 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) (@And.right _ _ (@QS_cmp _)) q292 q297 :); have q301 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 29 q22 97 rfl rfl) q299 q19 _ q298 q300 :); (Tropic.Mag.finish _ _ q301 :)
     have q303 := Tropic.Mag.weak q14 q49 q167 q52 q39 (Tropic.Pack.spot (Nat.pow 97 21)) (Tropic.spot_intro q14 q49 21 q39 97 rfl rfl) q38 (Tropic.Pack.spot (Nat.pow 97 22)) (Tropic.spot_intro q14 q49 22 q38 97 rfl rfl)
       (Tropic.Step.cost_ub _ _ q302) q295 (Tropic.Mag.twoMark q14 q167)
     have q304 := Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.cost_ub _ _ q302) q295
     have q305 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q14 q167)
     have q306 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q49 22 q38 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) (@And.left _ _ (@QS_cmp _)) q304 q305
     have q307 := Tropic.Mag.plus _ _ _ _ q288 _ (Tropic.Mag.plus _ _ _ _ q303 _ q306)
     have q308 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q49 21 q39 97 rfl rfl) _ q307 (@Tropic.checked q14 q49 _ 97 rfl (@Eq.refl Bool true))
     have q318 := fun (q314 : Tropic.Promo q14 true q15 q46) => have q315 := (Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.promo_cmp _ _ _ _ q314) (Tropic.Step.cmp_z _ _ _ _ q98) :); have q316 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q14 q49 30 q46 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) q128 q315 _ (@Tropic.Mag.plus q14 q49 q209 _ (@Tropic.Mag.strong q14 q49 q209 q20 q17 _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) q15 _
       (Tropic.spot_intro q14 q49 12 q15 97 rfl rfl) q98 q19) _ (@Tropic.Mag.weak q14 q49 q209 q52 q15 _ (Tropic.spot_intro q14 q49 12 q15 97 rfl rfl) q46 _ (Tropic.spot_intro q14 q49 30 q46 97 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q314)
       (Tropic.Step.cmp_z _ _ _ _ q98) q211)) (@Tropic.checked q14 q49 _ 97 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q183 q316) :)
     let q319 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q35 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))
     have q320 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q319 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q321 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q15 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))
     let q322 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q321
     have q323 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) q322
     have q324 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q320 q323
     have q325 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 q15 q35) (Tropic.X.NF.atom q14 q15) (Tropic.X.NF.atom q14 q35) q324
     let q326 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q319
     let q327 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) q326 q322
     have q328 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q321 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q329 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q320 q328 q226
     have q330 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q14 q15 true q46 q327 q325 q318) q329
     have q331 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q319 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q333 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q321
     have q334 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) q333
     have q335 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q320 q334
     have q336 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q321 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q339 := fun (q313 : ¬Tropic.Promo q14 true q15 q35) => have q332 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q14 q15 _ q35 _ (Tropic.X.NF.atom q14 q35) q313) q331 :); have q337 := (Tropic.X.D.doneNeg _ _ _ _ _
       (Tropic.X.D.plus _ _ _ _ _ _ q332 q330 q335) (Tropic.X.NF.atom q14 q15) q336 :); (@Iff.mp (0 < q15) (¬Tropic.Good q14 true true q15) (Tropic.Op.ltNot q14 q181 q15) (@And.left _ _ (@Q_large _)) q337 :)
     have q341 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q339)
     have q342 := Tropic.Step.cmp_link _ q52 _ _ q341 (Tropic.Step.cmp_z _ _ _ _ q98)
     have q344 := Tropic.Mag.ofUnit _ _ q209 _ (Tropic.Mag.negUnit _ _ _ q88)
     have q345 := Tropic.Mag.scaleLB _ _ q209 _ _ (Tropic.spot_intro q14 q49 15 q36 97 rfl rfl)
     have q349 := fun (q347 : Tropic.Good q14 false false q36) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q347)
     have q355 := @Iff.mp _ (¬Tropic.Cmp q14 q52 q15 q17) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q356 := Tropic.checked q14 q49 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 4))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 13)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 13))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 12))))))) 97 rfl rfl
     have q358 := fun (q346 : Tropic.Cmp q14 q52 q36 q17) => have q350 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q49 15 q36 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) q346 q349
       (Tropic.Mag.rootMark q14 q52) :); have q351 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q49 15 q36 97 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q172 _ q350) (@Tropic.checked q14 q49 _ 97 rfl (@Eq.refl Bool true)) :);
       have q352 := (Tropic.Mag.marked q14 q49 q52 q35 (Tropic.Pack.spot (Nat.pow 97 15)) (Tropic.spot_intro q14 q49 15 q36 97 rfl rfl) q351 :); have q353 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q52 _ q88) _ q352 :);
       have q354 := (Tropic.Mag.plus _ _ _ _ q353 _ (@Tropic.Mag.plus q14 q49 q52 _ (@Tropic.Mag.weak q14 q49 q52 q52 q35 _ (Tropic.spot_intro q14 q49 13 q35 97 rfl rfl) q36 _ (Tropic.spot_intro q14 q49 15 q36 97 rfl rfl)
       (@Tropic.Step.cost_lb q14 q35) q342 (Tropic.Mag.rootMark q14 q52)) _ (@Tropic.Mag.weak q14 q49 q52 q52 q15 _ (Tropic.spot_intro q14 q49 12 q15 97 rfl rfl) q35 _ (Tropic.spot_intro q14 q49 13 q35 97 rfl rfl) q341
       (Tropic.Step.cmp_z _ _ _ _ q98) (Tropic.Mag.rootMark q14 q52))) :); have q357 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 12 q15 97 rfl rfl) q355 q19 _ q354 q356 :);
       (Tropic.Mag.finish _ _ q357 :)
     have q359 := Tropic.Mag.weak q14 q49 q209 q52 q36 (Tropic.Pack.spot (Nat.pow 97 15)) (Tropic.spot_intro q14 q49 15 q36 97 rfl rfl) q35 (Tropic.Pack.spot (Nat.pow 97 13)) (Tropic.spot_intro q14 q49 13 q35 97 rfl rfl)
       (Tropic.Step.cost_ub _ _ q358) q349 q211
     have q364 := fun (q340 : Tropic.Promo q14 false q35 q46) => have q343 := (Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.promo_cmp _ _ _ _ q340) q342 :); have q360 := (Tropic.Mag.weak _ _ _ q52 _ _
       (Tropic.spot_intro q14 q49 13 q35 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 30 q46 97 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q340) q342 q211 :); have q361 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q344 _ q345) _
       (Tropic.Mag.plus _ _ _ _ q359 _ q360) :); have q362 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q49 30 q46 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) q128 q343 _ q361 (@Tropic.checked q14 q49 _ 97 rfl
       (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q183 q362) :)
     let q365 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q33 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))
     let q366 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q365
     have q367 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) q366
     have q368 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q336 q367
     have q369 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 q33 q15) (Tropic.X.NF.atom q14 q33) (Tropic.X.NF.atom q14 q15) q368
     have q370 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q14 q33 q15) (@QN_cast _))
     have q372 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q365 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q374 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q365 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q375 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q14) q333
     have q376 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q14) q333 q366 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q365) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q14)) q333 q374 q375
     have q378 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q14) q326
     have q379 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q14) q326 q322 q333 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q14)) q326 q328 q378
     have q383 := fun (q312 : ¬Tropic.Cmp q14 q52 q35 q33) => have q371 := (Tropic.X.D.small q14 true q35 true q33 q366 (Tropic.X.NF.atom q14 q33) q312 :); have q373 := (Tropic.X.D.negate q14 true q35 q366 (@Cash.Proof.leaf (Hy ℝ)
       (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q365) q371 q372 :); have q377 := (Tropic.X.D.plus _ _ _ _ _ _ q373 (Tropic.X.D.good _ _ q35 _ _ _ q369 q370) q376 :); have q380 := (Tropic.X.D.plus q14 true q35 q327 q333 q326
       (Tropic.X.D.lack _ _ _ _ _ q325 q364) q377 q379 :); have q381 := (Tropic.X.D.doneNeg _ _ _ _ _ q380 (Tropic.X.NF.atom q14 q35) q320 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q339) q381 :)
     have q384 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q383) q342
     have q385 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q14 q49 10 q33 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 11 q34 97 rfl rfl) (@Eq.refl (Hy ℝ) q34) q384
     have q386 := Tropic.Mag.ofUnit _ _ q167 _ (Tropic.Mag.negUnit _ _ _ q385)
     have q387 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q386 4) _ (@Tropic.Mag.times q14 q49 q167 _ (@Tropic.Mag.strong q14 q49 q167 q20 q17 _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) q15 _
       (Tropic.spot_intro q14 q49 12 q15 97 rfl rfl) q98 q19) 3)
     have q397 := Tropic.Mag.rootMark q14 (Tropic.Mag.join q14 (Tropic.Mag.join q14 q52 q16) (Scale.v G))
     have q398 := Tropic.Mag.weak _ _ _ _ _ _ q79 _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q81) (Tropic.Mag.rightMark _ _ _ _ q397)
     have q399 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) _ _ q79 q85 q19 _ q398 q86
     have q400 := Tropic.Mag.joinOut _ _ _ _ q399 (@Tropic.Mag.forceOut q14 q49 _ q16 q17 _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) _ _ q79 q81 q19 _ q398 q86)
     have q401 := Tropic.spot_intro q14 q49 33 (Scale.v polish) 97 rfl rfl
     have q403 := Tropic.Mag.marked _ _ _ _ _ q50 (@Tropic.Mag.rightMark q14 _ q22 q20 (@Tropic.Mag.leftMark q14 _ q167 q15 (@Tropic.Mag.rootMark q14 _)))
     have q404 := Tropic.Mag.plus _ _ _ _ q403 _ (@Tropic.Mag.weak q14 q49 _ q52 q20 _ (Tropic.spot_intro q14 q49 3 q20 97 rfl rfl) _ _ q50 (Tropic.Step.cost_lb q14 q20) (Tropic.Step.cmp_z _ _ _ _ q23) (@Tropic.Mag.twoMark q14 _))
     have q405 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q49 _ _ q88) _ q404
     have q406 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 3 q20 97 rfl rfl) q23 q19 _ q405 q56
     have q407 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q14 q49 _ q15 _ q95 (@Tropic.Mag.rightMark q14 _ q167 q15 (@Tropic.Mag.rootMark q14 _))) _ (@Tropic.Mag.weak q14 q49 _ q52 q15 _
       (Tropic.spot_intro q14 q49 12 q15 97 rfl rfl) _ _ q95 (Tropic.Step.cost_lb q14 q15) (Tropic.Step.cmp_z _ _ _ _ q98) (@Tropic.Mag.twoMark q14 _))
     have q408 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q49 _ _ q88) _ q407
     have q409 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 12 q15 97 rfl rfl) q98 q19 _ q408 q102
     have q412 := fun (q410 : Tropic.Good q14 false false q48) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q410)
     have q413 := Tropic.Mag.twoMark q14 (Tropic.Mag.join q14 q167 q15)
     have q420 := fun (q402 : Tropic.Cmp q14 q52 q48 q17) => have q414 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q49 32 q48 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) q402 q412 q413 :);
       have q415 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q49 _ _ (Tropic.Mag.negUnit _ _ _ q88)) _ q414 :); have q416 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q49 32 q48 97 rfl rfl) _ q415
       (@Tropic.checked q14 q49 _ 97 rfl (@Eq.refl Bool true)) :); have q417 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q49 19 q16 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) (@And.right _ _ (@QS_cmp _))
       (Tropic.Step.cmp_z _ _ _ _ q18) q416 :); have q418 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 19 q16 97 rfl rfl) q18 q19 _ q417 (@Tropic.checked q14 q49 _ 97 rfl
       (@Eq.refl Bool true)) :); have q419 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q406 q409) q418 :); (Tropic.Mag.finish _ _ q419 :)
     have q421 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q14 _ _ _ q397)
     have q422 := Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q14 q49 32 q48 97 rfl rfl) _ _ q401 (Tropic.Step.cost_ub _ _ q420) q412 q421
     have q423 := Tropic.Mag.plus _ _ _ _ q422 _ (@Tropic.Mag.weak q14 q49 _ q16 _ _ q401 q17 _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_link q14 q52 q48 _
       (Tropic.Step.cost_ub _ _ q420) q412) (@Tropic.Mag.rightMark q14 _ q52 q16 (@Tropic.Mag.leftMark q14 _ _ _ q397)))
     have q424 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q49 _ _ (Tropic.Mag.negUnit _ _ _ q88)) _ q423
     have q425 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q49 32 q48 97 rfl rfl) _ q424 (@Tropic.checked q14 q49 _ 97 rfl (@Eq.refl Bool true))
     have q429 := fun (q396 : ¬Tropic.Cmp q14 (Scale.v G) q29 q17) => have q426 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q49 14 q29 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) (And.right
       (Gain.cost Player.pool)) (Tropic.Step.cmp_z _ _ _ _ q396) q425 :); have q427 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 14 q29 97 rfl rfl) q396 q19 _ q426
       (@Tropic.checked q14 q49 _ 97 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q400 q427) :)
     have q430 := Tropic.Op.impApp _ _ (@Scale.res_approx G q29) (Classical.byContradiction q429)
     have q431 := @Iff.mp _ (¬Tropic.Cmp q14 (Scale.v G) q17 q47) (@Iff.refl _) q430
     have q436 := Tropic.Mag.ofUnit _ _ q185 _ (Tropic.Mag.negUnit _ _ _ q88)
     have q437 := Tropic.Mag.times q14 q49 q185 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 4))) q436 2
     have q440 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q49 0 q25 97 rfl rfl) _ (@Tropic.Mag.plus q14 q49 q185 _ (@Tropic.Mag.plus q14 q49 q185 _ (@Tropic.Mag.weak q14 q49 q185 q52 q25 _
       (Tropic.spot_intro q14 q49 0 q25 97 rfl rfl) q24 _ (Tropic.spot_intro q14 q49 1 q24 97 rfl rfl) (Tropic.Step.cost_ub _ _ q247) q175 q190) _ (Tropic.Mag.marked _ _ _ _ _ q50 q200)) _ (@Tropic.Mag.plus q14 q49 q185 _
       (@Tropic.Mag.weak q14 q49 q185 q52 q20 _ (Tropic.spot_intro q14 q49 3 q20 97 rfl rfl) _ _ q50 (Tropic.Step.cost_lb q14 q20) (Tropic.Step.cmp_z _ _ _ _ q23) q190) _ (@Tropic.Mag.weak q14 q49 q185 q52 q24 _
       (Tropic.spot_intro q14 q49 1 q24 97 rfl rfl) q20 _ (Tropic.spot_intro q14 q49 3 q20 97 rfl rfl) (Classical.byContradiction q264) q240 q190))) (@Tropic.checked q14 q49 _ 97 rfl (@Eq.refl Bool true))
     let q450 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q30 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))
     have q451 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q450 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q452 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q29 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))
     let q453 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q452
     have q454 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q14) q453
     have q455 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q451 q454
     have q456 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 q29 q30) (Tropic.X.NF.atom q14 q29) (Tropic.X.NF.atom q14 q30) q455
     have q458 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q452 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q459 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q458 q451 q226
     have q461 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q450)
     have q462 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q458 q461
     let q472 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q34 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))
     have q473 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q472 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q474 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q473 q454
     have q475 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 q29 q34) (Tropic.X.NF.atom q14 q29) (Tropic.X.NF.atom q14 q34) q474
     have q476 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q14 q29 q34) pool_val)
     have q479 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q452 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q480 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q472)
     have q481 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q479 q480
     have q484 := Iff.mpr (Tropic.Step.inv_good q14 q33 q34 rfl true false) (trop_hnatCast (QN 506000000))
     have q487 := fun (q471 : ¬Tropic.Cmp q14 q52 q34 q29) => have q477 := (Tropic.X.D.small q14 true q34 true q29 q453 (Tropic.X.NF.atom q14 q29) q471 :); have q478 := (Tropic.X.D.negate q14 true q34 q453 (@Cash.Proof.leaf (Hy ℝ)
       (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q452) q477 q458 :); have q482 := (Tropic.X.D.plus _ _ _ _ _ _ q478 (Tropic.X.D.good _ _ q34 _ _ _ q475 q476) q481 :); have q483 := (Tropic.X.D.doneNeg _ _ _ _ _ q482
       (Tropic.X.NF.atom q14 q34) q473 :); have q485 := (Iff.mp (Tropic.Step.inv_good q14 q33 q34 rfl false false) (Tropic.Step.sign_zero _ _ q484 q483) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q383) q342 q485 :)
     have q490 := fun (q488 : Tropic.Good q14 false false q34) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q383) q342 (@Iff.mp _ _ (Tropic.Step.inv_good q14 q33 q34 rfl false false) q488)
     have q491 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q14 q29 q34) pool_val)
     have q492 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q458 q473 q226
     have q493 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q29 _ _ _ q475 q491) q492
     have q494 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q472 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q496 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q452)
     have q497 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q473 q496
     have q502 := fun (q470 : ¬Tropic.Cmp q14 q52 q29 q34) => have q495 := (Tropic.X.D.small q14 true q29 true q34 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q472) (Tropic.X.NF.atom q14 q34) q470 :);
       have q498 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q495 q494) q493 q497 :); have q499 := (Tropic.X.D.doneNeg _ _ _ _ _ q498 (Tropic.X.NF.atom q14 q29) q479 :); have q500 := (Tropic.Step.sign_zero q14 q29 (And.left
       (Gain.cost Player.pool)) q499 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q487) q490 q500 :)
     have q503 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q487) q490
     have q504 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q49 14 q29 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 11 q34 97 rfl rfl) (Classical.byContradiction q502) q503 (Tropic.Mag.twoMark q14 q167)
     have q520 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q14) q319
     have q521 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q520 rfl
     have q522 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14)
       (⟨0, 2, 0⟩) q319)
     have q524 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q520 rfl
     have q525 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q14) q321
     have q526 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q525 rfl
     let q527 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨2, 0, 0⟩) q319
     let q528 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 2, 0⟩) q321
     have q529 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q14) q527 q528
     have q530 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q524 q526 q529
     let q532 := 2 * q33
     have q533 := Tropic.Op.scaleMul q14 2 q33 q532 1 2 rfl (Tropic.Op.castRow q14 2)
     have q534 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q14) q365
     have q535 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q534 rfl
     let q536 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨2, 0, 0⟩) q365
     have q537 := Tropic.X.NF.scale q14 q33 q532 q366 q536 0 2 1 0 rfl q533 (Tropic.X.NF.atom q14 q33) q535
     have q538 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q365 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q539 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) q144
     let q540 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 2, 0⟩) q365
     have q541 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q14) q540 q144 q536 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q14)) q144 q538 q539
     have q542 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 q41 q532) (Tropic.X.NF.atom q14 q41) q537 q541
     have q543 := @Iff.mp _ (Tropic.Good q14 true true (Tropic.Op.sub q14 q41 q532)) (Tropic.Op.leSub q14 q41 q532) (reads_bound r)
     have q544 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q538 q275 q226
     have q545 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q42 _ _ _ q542 q543) q544
     have q546 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q14 q33 q15) (@QN_cast _))
     have q547 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q525 rfl
     have q548 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q534 rfl
     let q549 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨2, 0, 0⟩) q321
     have q550 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q14) q549 q540
     have q551 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q547 q548 q550
     have q552 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q42 _ _ _ q369 q546) q551
     have q553 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q365 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q554 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q14) q549
     have q555 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q14) q549 q540 q536 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q14)) q549 q553 q554
     let q556 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q143
     have q557 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q14) q549 q556
     have q558 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q555 q557
     have q559 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q321 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q560 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q14) q527
     have q561 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q14) q527 q528 q549 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q14)) q527 q559 q560
     have q562 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q14) q527 q556
     have q563 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q14) q549 q556 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) q527 q528) q527 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) q527 q556) q561 q562
     have q565 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) q556
     have q566 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q319 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q567 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14)))
     have q568 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q566 q567
     have q569 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q568 q565
     have q577 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q49 0 q25 97 rfl rfl) _ (@Tropic.Mag.plus q14 q49 q82 _ (@Tropic.Mag.plus q14 q49 q82 _ (@Tropic.Mag.weak q14 q49 q82 q52 q25 _
       (Tropic.spot_intro q14 q49 0 q25 97 rfl rfl) q24 _ (Tropic.spot_intro q14 q49 1 q24 97 rfl rfl) (Tropic.Step.cost_ub _ _ q247) q175 (Tropic.Mag.leftMark _ _ _ _ q90)) _ (Tropic.Mag.marked _ _ _ _ _ q50 q89)) _
       (@Tropic.Mag.plus q14 q49 q82 _ q91 _ (@Tropic.Mag.weak q14 q49 q82 q52 q24 _ (Tropic.spot_intro q14 q49 1 q24 97 rfl rfl) q20 _ (Tropic.spot_intro q14 q49 3 q20 97 rfl rfl) (Classical.byContradiction q264) q240
       (Tropic.Mag.leftMark _ _ _ _ q90)))) (@Tropic.checked q14 q49 _ 97 rfl (@Eq.refl Bool true))
     have q581 := Tropic.Mag.ofUnit _ _ q82 _ (Tropic.Mag.negUnit _ _ _ q88)
     have q582 := Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q14 q49 21 q39 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 22 q38 97 rfl rfl) (Tropic.Step.cost_ub _ _ q302) q295 (Tropic.Mag.leftMark _ _ _ _ q90)
     have q583 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q49 22 q38 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) (@And.left _ _ (@QS_cmp _)) q304 (Tropic.Mag.rightMark _ _ _ _ q90)
     have q584 := Tropic.Mag.plus _ _ _ _ q581 _ (Tropic.Mag.plus _ _ _ _ q582 _ q583)
     have q585 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q49 21 q39 97 rfl rfl) _ q584 (@Tropic.checked q14 q49 _ 97 rfl (@Eq.refl Bool true))
     let q601 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q26 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))
     let q602 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q601
     have q604 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q601 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q605 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q14) q602
     let q606 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q27 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))
     have q607 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q606 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q608 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q607 q605
     have q609 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 q26 q27) (Tropic.X.NF.atom q14 q26) (Tropic.X.NF.atom q14 q27) q608
     let q610 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q606
     have q612 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q601 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q613 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) q610
     have q614 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q14) q602 q610 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q601) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q14)) q610 q612 q613
     let q617 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q606
     have q619 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q606 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q621 := Tropic.X.NF.sub q14 q181 q27 q63 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q14)) q617 q610 (Tropic.Op.subRow q14 q181 q27) rfl (Tropic.X.NF.atom q14 q27) q607
     have q622 := Tropic.X.D.good q14 true q63 false q27 q617 (Tropic.X.NF.atom q14 q27) (@Iff.mp _ _ (@RTrop.le G _ q10) (@Ray.energy_nonneg G κ C _ _))
     have q623 := Tropic.X.D.doneNeg q14 true q63 q617 q610 q622 q621 q619
     have q628 := Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q14 q49 0 q25 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 1 q24 97 rfl rfl) (Tropic.Step.cost_ub _ _ q247) q175 (Tropic.Mag.twoMark q14 q51)
     have q629 := Tropic.Mag.marked _ _ _ _ _ q50 (@Tropic.Mag.rightMark q14 q51 _ q20 (@Tropic.Mag.rootMark q14 q51))
     have q630 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q628 _ q629) _ (@Tropic.Mag.plus q14 q49 q51 _ q53 _ (@Tropic.Mag.weak q14 q49 q51 q52 q24 _ (Tropic.spot_intro q14 q49 1 q24 97 rfl rfl) q20 _
       (Tropic.spot_intro q14 q49 3 q20 97 rfl rfl) (Classical.byContradiction q264) q240 (Tropic.Mag.twoMark q14 q51)))
     have q631 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q49 0 q25 97 rfl rfl) _ q630 (@Tropic.checked q14 q49 _ 97 rfl (@Eq.refl Bool true))
     have q640 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q14 q51 _ q20 (@Tropic.Mag.rootMark q14 q51))
     have q641 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q14 q49 15 q36 97 rfl rfl) q640
     have q642 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q51 _ q88) _ q641
     have q643 := Tropic.Mag.plus _ _ _ _ q642 _ (@Tropic.Mag.plus q14 q49 q51 _ (@Tropic.Mag.weak q14 q49 q51 q52 q35 _ (Tropic.spot_intro q14 q49 13 q35 97 rfl rfl) q36 _ (Tropic.spot_intro q14 q49 15 q36 97 rfl rfl)
       (@Tropic.Step.cost_lb q14 q35) q342 (Tropic.Mag.twoMark q14 q51)) _ (@Tropic.Mag.weak q14 q49 q51 q52 q15 _ (Tropic.spot_intro q14 q49 12 q15 97 rfl rfl) q35 _ (Tropic.spot_intro q14 q49 13 q35 97 rfl rfl) q341
       (Tropic.Step.cmp_z _ _ _ _ q98) (Tropic.Mag.twoMark q14 q51)))
     have q644 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 12 q15 97 rfl rfl) q98 q19 _ q643 q356
     have q646 := fun (q1 : ¬Much (jGoal G) q11 1) => have q66 := (fun (q65 : ¬Grow (jGoal G) 1 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q65) :); have q67 := (@Iff.mp _ (Tropic.Cmp q14 q24 q17 q32) (@RTrop.grow G (jGoal G) 1 q11)
       (Classical.byContradiction q66) :); have q69 := (fun (q64 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q27) => have q68 := (Tropic.Step.prod_right q14 q31 q27 q32 rfl (@Iff.mp _ _ (@Tropic.Op.eqZero q14 q27) q64) :);
       (Tropic.Step.cmp_link _ _ _ _ q67 q19 q68 :) :); have q70 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 0 q10) (Iff.mpr (@Iff.refl _) q69) :); have q72 := (fun (q62 : ¬Tropic.Cmp q14 (Scale.v G) q17 q63) => @Iff.mp _ (¬¬Grow
       (Scale.v G) 1 q63) (@Iff.refl _) q70 (@Iff.mpr _ _ (@Iff.refl _) q62) :); have q76 := (fun (q74 : Tropic.Good q14 false false q27) => Tropic.Step.cmp_link _ _ _ _ q67 q19 (Tropic.Step.prod_right q14 q31 q27 q32 rfl q74) :);
       have q165 := (fun (q163 : Tropic.Good q14 false false q31) => Tropic.Step.cmp_link _ _ _ _ q67 q19 (Tropic.Step.prod_left q14 q31 q27 q32 rfl q163) :); have q166 := (Tropic.Mag.ofMul q14 q49 q30 (Tropic.Pack.spot (Nat.pow 97 6))
       (Tropic.spot_intro q14 q49 6 q30 97 rfl rfl) q30 (Tropic.Pack.spot (Nat.pow 97 6)) (Tropic.spot_intro q14 q49 6 q30 97 rfl rfl) q31 (Tropic.Pack.spot (Nat.pow 97 7)) (Tropic.spot_intro q14 q49 7 q31 97 rfl rfl)
       (Tropic.Op.powTwo q14 q30) q165 :); have q168 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q167 _ q166) 2 :); have q169 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q14 q49 _ _
       (@Tropic.Mag.ofUnit q14 q49 _ _ q88) 3) _ q168 :); have q170 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q14 q49 q167 _ (@Tropic.Mag.ofMul q14 q49 q31 _ (Tropic.spot_intro q14 q49 7 q31 97 rfl rfl) q27 _
       (@Tropic.spot_intro q14 q49 8 q27 97 rfl rfl) q32 _ (@Tropic.spot_intro q14 q49 9 q32 97 rfl rfl) rfl (@Tropic.Step.cmp_link q14 q24 q17 q32 q67 q19))) 2 :); have q268 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 9 q32 97 rfl rfl) q67 q19 q267 :); have q269 := (Tropic.Mag.plus _ _ _ _ q170 _ (Tropic.Mag.times _ _ _ _ q268 2) :); have q435 := (fun
       (q432 : Tropic.Good q14 false false q30) => have q433 := (Tropic.Step.prod_left q14 q30 q30 q31 (Tropic.Op.powTwo q14 q30) q432 :); (Tropic.Step.cmp_link _ _ _ _ q67 q19 (Tropic.Step.prod_left q14 q31 q27 q32 rfl q433) :) :);
       have q438 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q14 q49 7 q31 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 8 q27 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 9 q32 97 rfl rfl) rfl (Tropic.Step.cmp_link _ _ _ _ q67 q19) :);
       have q439 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q185 _ q166) _ (Tropic.Mag.ofUnit _ _ q185 _ q438) :); have q441 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) _ _
       (Tropic.spot_intro q14 q49 9 q32 97 rfl rfl) q67 q19 q440 :); have q443 := (Tropic.Mag.weak q14 q49 q185 (Scale.v G) q27 (Tropic.Pack.spot (Nat.pow 97 8)) (Tropic.spot_intro q14 q49 8 q27 97 rfl rfl) q17 (Tropic.Pack.spot
       (Nat.pow 97 4)) (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) (Tropic.X.G.upper _ _ _ (XRTrop.val G q10) rfl) q76 q186 :); have q449 := (fun (q395 : Tropic.Cmp q14 q52 q30 q47) => have q442 := (Tropic.Mag.strong _ _ q185 _ _ _
       (Tropic.spot_intro q14 q49 31 q47 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) q431 (Tropic.Step.cmp_link _ _ _ _ q395 q435) :); have q444 := (Tropic.Mag.plus _ _ _ _ q443 _ (@Tropic.Mag.times q14 q49 q185 _
       (@Tropic.Mag.weak q14 q49 q185 q52 q30 _ (Tropic.spot_intro q14 q49 6 q30 97 rfl rfl) q47 _ (Tropic.spot_intro q14 q49 31 q47 97 rfl rfl) q395 q435 q190) 2) :); have q445 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q441 _ q442) _ q444 :); have q446 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q437 _ q439) _ q445 :); have q447 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q49 31 q47 97 rfl rfl) _ _
       (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) q431 (Tropic.Step.cmp_link _ _ _ _ q395 q435) _ q446 (@Tropic.checked q14 q49 _ 97 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q199 q447) :) :);
       have q457 := (Tropic.X.D.small q14 false q30 true q47 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) q453 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q450)) q456 q449 :); have q467 := (fun
       (q394 : ¬Tropic.Cmp q14 q52 q30 q29) => have q460 := (Tropic.X.D.small q14 false q30 false q29 q453 (Tropic.X.NF.atom q14 q29) q394 :); have q463 := (Tropic.X.D.plus _ _ _ _ _ _ q460 (Tropic.X.D.negate _ _ _ _ _ q457 q459) q462 :);
       have q464 := (Tropic.X.D.donePos _ _ _ _ q463 (Tropic.X.NF.atom q14 q30) :); have q465 := (Tropic.Step.prod_left q14 q30 q30 q31 (Tropic.Op.powTwo q14 q30) q464 :); (Tropic.Step.cmp_link _ _ _ _ q67 q19
       (Tropic.Step.prod_left q14 q31 q27 q32 rfl q465) :) :); have q468 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q49 6 q30 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 14 q29 97 rfl rfl) (Classical.byContradiction q467) q435
       (Tropic.Mag.twoMark q14 q167) :); have q578 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 9 q32 97 rfl rfl) q67 q19 q577 :); have q579 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.times q14 q49 q82 _ (@Tropic.Mag.ofUnit q14 q49 q82 _ q438) 2) _ (Tropic.Mag.times _ _ _ _ q578 2) :); have q580 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q49 q82 _ (@Tropic.Mag.times q14 q49 q82 _
       (Tropic.Mag.ofUnit _ _ q82 _ q88) 3) _ (@Tropic.Mag.times q14 q49 q82 _ (@Tropic.Mag.ofUnit q14 q49 q82 _ q166) 2)) _ q579 :); have q600 := (fun (q73 : Tropic.Cmp q14 q52 q27 q26) => have q77 := (Tropic.Step.prod_nz q14 q26 q26 q40
       (Tropic.Op.powTwo q14 q26) (Tropic.Step.cmp_link _ _ _ _ q73 q76) (Tropic.Step.cmp_link _ _ _ _ q73 q76) :); have q270 := (Tropic.Mag.ofMul q14 q49 q26 (Tropic.Pack.spot (Nat.pow 97 23))
       (Tropic.spot_intro q14 q49 23 q26 97 rfl rfl) q26 (Tropic.Pack.spot (Nat.pow 97 23)) (Tropic.spot_intro q14 q49 23 q26 97 rfl rfl) q40 (Tropic.Pack.spot (Nat.pow 97 24)) (Tropic.spot_intro q14 q49 24 q40 97 rfl rfl)
       (Tropic.Op.powTwo q14 q26) q77 :); have q271 := (Tropic.Mag.negUnit q14 q49 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 23)) (Tropic.Pack.spot (Nat.pow 97 23))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 97 24)))) q270 :); have q284 := (fun (q272 : Tropic.Good q14 false false q42) => have q273 := (Tropic.X.D.good _ _ q44 _ _ q151 q148 (Tropic.Step.of_zero q14 q42 true q272) :); have q280 := (Tropic.X.D.doneNeg _ _ _ _ _
       (Tropic.X.D.negate _ _ _ _ _ q273 q276) q158 q279 :); have q281 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q152 q158) q280 :); have q282 := (Tropic.Step.prod_left _ _ _ _ (Tropic.Op.powSplit q14 q42 1 2) q281 :);
       (Tropic.Step.cmp_link q14 q38 q40 q45 (@growth _ _ _ _ _ qi2 qi3 qi4 pos z r) q77 q282 :) :); have q285 := (Tropic.Step.prod_nz q14 q42 q42 q43 (Tropic.Op.powTwo q14 q42) q284 q284 :); have q286 := (Tropic.Mag.ofMul q14 q49 q42
       (Tropic.Pack.spot (Nat.pow 97 25)) (Tropic.spot_intro q14 q49 25 q42 97 rfl rfl) q42 (Tropic.Pack.spot (Nat.pow 97 25)) (Tropic.spot_intro q14 q49 25 q42 97 rfl rfl) q43 (Tropic.Pack.spot (Nat.pow 97 26))
       (Tropic.spot_intro q14 q49 26 q43 97 rfl rfl) (Tropic.Op.powTwo q14 q42) q285 :); have q287 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q167 _ q271) _ (Tropic.Mag.ofUnit _ _ q167 _ q286) :);
       have q309 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q49 24 q40 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 28 q45 97 rfl rfl) (@growth _ _ _ _ _ qi2 qi3 qi4 pos z r) q77 q308 :); have q310 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q14 q49 q167 _ (@Tropic.Mag.ofMul q14 q49 q44 _ (@Tropic.spot_intro q14 q49 27 q44 97 rfl rfl) q43 _ (Tropic.spot_intro q14 q49 26 q43 97 rfl rfl) q45 _ (@Tropic.spot_intro q14 q49 28 q45 97 rfl rfl)
       (Tropic.Op.powSplit q14 q42 1 2) (@Tropic.Step.cmp_link q14 q38 q40 q45 (@growth _ _ _ _ _ qi2 qi3 qi4 pos z r) q77))) _ q309 :); have q311 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q169 _ q269) _
       (Tropic.Mag.plus _ _ _ _ q287 _ q310) :); have q391 := (fun (q388 : Tropic.Good q14 false false q44) => have q389 := (Tropic.Step.prod_left _ _ _ _ (Tropic.Op.powSplit q14 q42 1 2) q388 :); (Tropic.Step.cmp_link q14 q38 q40 q45
       (@growth _ _ _ _ _ qi2 qi3 qi4 pos z r) q77 q389 :) :); have q469 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q14 q49 q167 _ (@Tropic.Mag.weak q14 q49 q167 q52 q27 _ (@Tropic.spot_intro q14 q49 8 q27 97 rfl rfl) q26 _
       (Tropic.spot_intro q14 q49 23 q26 97 rfl rfl) q73 q76 (Tropic.Mag.twoMark q14 q167)) 2) _ (Tropic.Mag.times _ _ _ _ q468 4) :); have q586 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q49 24 q40 97 rfl rfl) _ _
       (Tropic.spot_intro q14 q49 28 q45 97 rfl rfl) (@growth _ _ _ _ _ qi2 qi3 qi4 pos z r) q77 q585 :); have q596 := (fun (q78 : Tropic.Cmp q14 q52 q44 q42) => have q392 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q14 q49 27 q44 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 25 q42 97 rfl rfl) q78 q391 (Tropic.Mag.twoMark q14 q167) :); have q393 := (Tropic.Mag.plus _ _ _ _ q392 _ (@Tropic.Mag.times q14 q49 q167 _
       (@Tropic.Mag.weak q14 q49 q167 q52 q15 _ (Tropic.spot_intro q14 q49 12 q15 97 rfl rfl) q35 _ (Tropic.spot_intro q14 q49 13 q35 97 rfl rfl) q341 (Tropic.Step.cmp_z _ _ _ _ q98) (Tropic.Mag.twoMark q14 q167)) 4) :); have q510 := (fun
       (q159 : Tropic.Cmp q14 q52 q42 q17) => have q505 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q504 4) _ (@Tropic.Mag.times q14 q49 q167 _ (@Tropic.Mag.weak q14 q49 q167 q52 q42 _
       (Tropic.spot_intro q14 q49 25 q42 97 rfl rfl) q17 _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) q159 q284 (Tropic.Mag.twoMark q14 q167)) 3) :); have q506 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q14 q49 q167 _
       (@Tropic.Mag.weak q14 q49 q167 q52 q35 _ (Tropic.spot_intro q14 q49 13 q35 97 rfl rfl) q33 _ (Tropic.spot_intro q14 q49 10 q33 97 rfl rfl) (Classical.byContradiction q383) q342 (Tropic.Mag.twoMark q14 q167)) 4) _ q505 :);
       have q507 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q387 _ q393) _ (Tropic.Mag.plus _ _ _ _ q469 _ q506) :); have q508 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) _ _
       (Tropic.spot_intro q14 q49 12 q15 97 rfl rfl) q98 q19 _ (Tropic.Mag.plus _ _ _ _ q311 _ q507) (@Tropic.checked q14 q49 _ 97 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q162 q508) :) :);
       have q511 := (Tropic.X.D.small _ true _ true q17 _ (Tropic.X.NF.one q14) q510 :); have q513 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q49 q167 _ (Tropic.Mag.times _ _ _ _ q386 4) _ q392) _ (@Tropic.Mag.plus q14 q49 q167 _
       (@Tropic.Mag.weak q14 q49 q167 q52 q15 _ (Tropic.spot_intro q14 q49 12 q15 97 rfl rfl) q35 _ (Tropic.spot_intro q14 q49 13 q35 97 rfl rfl) q341 (Tropic.Step.cmp_z _ _ _ _ q98) (Tropic.Mag.twoMark q14 q167)) _
       (@Tropic.Mag.times q14 q49 q167 _ (@Tropic.Mag.weak q14 q49 q167 q52 q27 _ (Tropic.spot_intro q14 q49 8 q27 97 rfl rfl) q26 _ (Tropic.spot_intro q14 q49 23 q26 97 rfl rfl) q73 q76 (Tropic.Mag.twoMark q14 q167)) 2)) :);
       have q518 := (fun (q512 : Tropic.Cmp q14 q52 q42 q35) => have q514 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q49 q167 _ (Tropic.Mag.times _ _ _ _ q468 4) _ (@Tropic.Mag.times q14 q49 q167 _
       (@Tropic.Mag.weak q14 q49 q167 q52 q35 _ (Tropic.spot_intro q14 q49 13 q35 97 rfl rfl) q33 _ (Tropic.spot_intro q14 q49 10 q33 97 rfl rfl) (Classical.byContradiction q383) q342 (Tropic.Mag.twoMark q14 q167)) 4)) _
       (@Tropic.Mag.plus q14 q49 q167 _ (Tropic.Mag.times _ _ _ _ q504 4) _ (@Tropic.Mag.times q14 q49 q167 _ (@Tropic.Mag.weak q14 q49 q167 q52 q42 _ (Tropic.spot_intro q14 q49 25 q42 97 rfl rfl) q35 _
       (Tropic.spot_intro q14 q49 13 q35 97 rfl rfl) q512 q284 (Tropic.Mag.twoMark q14 q167)) 3)) :); have q515 := (Tropic.Mag.plus _ _ _ _ q311 _ (Tropic.Mag.plus _ _ _ _ q513 _ q514) :); have q516 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 12 q15 97 rfl rfl) q98 q19 _ q515 (@Tropic.checked q14 q49 _ 97 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
       (Tropic.Mag.joinOut _ _ _ _ q162 q516) :) :); have q519 := (Tropic.X.D.small q14 true q42 true q35 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q319) (Tropic.X.NF.atom q14 q35) q518 :);
       have q523 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q511 q274) (Tropic.X.D.scale _ _ _ _ _ _ _ _ q519 q521) q522 :); have q575 := (fun (q129 : ¬Tropic.Promo q14 true q42 q46) =>
       have q531 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q325 q129) q530 :); have q564 := (Tropic.X.D.plus _ _ _ _ _ _ q531 (Tropic.X.D.plus _ _ _ _ _ _ q545 q552 q558) q563 :);
       have q570 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q523 q564 q569) q148 q279 :); have q571 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q44 _ _ q151 q148 q570) q276 :);
       have q572 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q152 q158) (Tropic.X.D.doneNeg _ _ _ _ _ q571 q158 q279) :); have q573 := (Tropic.Step.prod_left _ _ _ _ (Tropic.Op.powSplit q14 q42 1 2) q572 :);
       (Tropic.Step.cmp_link q14 q38 q40 q45 (@growth _ _ _ _ _ qi2 qi3 qi4 pos z r) q77 q573 :) :); have q576 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q575) :); have q587 := (Tropic.Mag.plus _ _ _ _ q586 _
       (@Tropic.Mag.times q14 q49 q82 _ (@Tropic.Mag.strong q14 q49 q82 _ q46 _ (Tropic.spot_intro q14 q49 30 q46 97 rfl rfl) q17 _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) q128 (Tropic.Step.cmp_link _ q52 _ _ q576 q284)) 2) :);
       have q588 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q49 q82 _ (@Tropic.Mag.ofMul q14 q49 q44 _ (Tropic.spot_intro q14 q49 27 q44 97 rfl rfl) q43 _ (Tropic.spot_intro q14 q49 26 q43 97 rfl rfl) q45 _
       (Tropic.spot_intro q14 q49 28 q45 97 rfl rfl) (Tropic.Op.powSplit q14 q42 1 2) (@Tropic.Step.cmp_link q14 q38 q40 q45 (@growth _ _ _ _ _ qi2 qi3 qi4 pos z r) q77))) _ q587 :); have q589 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.plus q14 q49 q82 _ (@Tropic.Mag.ofUnit q14 q49 q82 _ q271) _ (@Tropic.Mag.ofUnit q14 q49 q82 _ q286)) _ q588 :); have q590 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q49 q82 _ (@Tropic.Mag.times q14 q49 q82 _
       (@Tropic.Mag.ofUnit q14 q49 q82 _ (Tropic.Mag.negUnit _ _ _ q385)) 4) _ (@Tropic.Mag.times q14 q49 q82 _ (@Tropic.Mag.strong q14 q49 q82 q20 q17 _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) q15 _
       (Tropic.spot_intro q14 q49 12 q15 97 rfl rfl) q98 q19) 4)) _ (@Tropic.Mag.plus q14 q49 q82 _ (@Tropic.Mag.weak q14 q49 q82 q52 q44 _ (Tropic.spot_intro q14 q49 27 q44 97 rfl rfl) q42 _
       (Tropic.spot_intro q14 q49 25 q42 97 rfl rfl) q78 q391 (Tropic.Mag.leftMark _ _ _ _ q90)) _ (@Tropic.Mag.times q14 q49 q82 _ (@Tropic.Mag.weak q14 q49 q82 q52 q15 _ (Tropic.spot_intro q14 q49 12 q15 97 rfl rfl) q35 _
       (Tropic.spot_intro q14 q49 13 q35 97 rfl rfl) q341 (Tropic.Step.cmp_z _ _ _ _ q98) (Tropic.Mag.leftMark _ _ _ _ q90)) 4)) :); have q591 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q14 q49 q82 _
       (@Tropic.Mag.weak q14 q49 q82 q52 q35 _ (Tropic.spot_intro q14 q49 13 q35 97 rfl rfl) q33 _ (Tropic.spot_intro q14 q49 10 q33 97 rfl rfl) (Classical.byContradiction q383) q342 (Tropic.Mag.leftMark _ _ _ _ q90)) 4) _
       (@Tropic.Mag.plus q14 q49 q82 _ (@Tropic.Mag.times q14 q49 q82 _ (@Tropic.Mag.weak q14 q49 q82 q52 q29 _ (Tropic.spot_intro q14 q49 14 q29 97 rfl rfl) q34 _ (Tropic.spot_intro q14 q49 11 q34 97 rfl rfl)
       (Classical.byContradiction q502) q503 (Tropic.Mag.leftMark _ _ _ _ q90)) 4) _ (@Tropic.Mag.times q14 q49 q82 _ (@Tropic.Mag.weak q14 q49 q82 q52 q42 _ (Tropic.spot_intro q14 q49 25 q42 97 rfl rfl) q46 _
       (Tropic.spot_intro q14 q49 30 q46 97 rfl rfl) q576 q284 (Tropic.Mag.leftMark _ _ _ _ q90)) 3)) :); have q592 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q49 q82 _ (@Tropic.Mag.times q14 q49 q82 _
       (@Tropic.Mag.weak q14 q49 q82 q52 q27 _ (Tropic.spot_intro q14 q49 8 q27 97 rfl rfl) q26 _ (Tropic.spot_intro q14 q49 23 q26 97 rfl rfl) q73 q76 (Tropic.Mag.leftMark _ _ _ _ q90)) 2) _ (@Tropic.Mag.times q14 q49 q82 _
       (@Tropic.Mag.weak q14 q49 q82 q52 q30 _ (Tropic.spot_intro q14 q49 6 q30 97 rfl rfl) q29 _ (Tropic.spot_intro q14 q49 14 q29 97 rfl rfl) (Classical.byContradiction q467) q435 (Tropic.Mag.leftMark _ _ _ _ q90)) 4)) _ q591 :);
       have q593 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q580 _ q589) _ (Tropic.Mag.plus _ _ _ _ q590 _ q592) :); have q594 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q49 30 q46 97 rfl rfl) _ _
       (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) q128 (Tropic.Step.cmp_link _ q52 _ _ q576 q284) _ q593 (@Tropic.checked q14 q49 _ 97 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q111 q594) :) :);
       have q597 := (Tropic.X.D.small q14 false q44 false q42 q151 q148 q596 :); have q598 := (Tropic.Step.prod_left _ _ _ _ (Tropic.Op.powSplit q14 q42 1 2) (Tropic.X.D.donePos _ _ _ _ q597 q158) :); (Tropic.Step.cmp_link q14 q38 q40 q45
       (@growth _ _ _ _ _ qi2 qi3 qi4 pos z r) q77 q598 :) :); have q603 := (Tropic.X.D.small q14 true q27 true q26 q602 (Tropic.X.NF.atom q14 q26) q600 :); have q626 := (fun (q61 : ¬Tropic.Promo q14 false q27 q28) =>
       have q611 := (Tropic.X.D.lack q14 q27 false q28 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) q602 q610) q609 q61 :); have q615 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q603 q604) q611 q614 :);
       have q616 := (Tropic.X.D.doneNeg _ _ _ _ _ q615 (Tropic.X.NF.atom q14 q27) q607 :); have q618 := (Tropic.X.D.good q14 true q63 true q27 q617 (Tropic.X.NF.atom q14 q27) q616 :);
       have q620 := (Tropic.X.D.negate q14 true q63 q617 q610 q618 q619 :); have q624 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q620 q621) q623 :); (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q72) q19 q624 :) :); have q627 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q626) :); have q632 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) _ _
       (Tropic.spot_intro q14 q49 9 q32 97 rfl rfl) q67 q19 q631 :); have q633 := (Tropic.Mag.plus _ _ _ _ q632 _ (@Tropic.Mag.times q14 q49 q51 _ (@Tropic.Mag.ofUnit q14 q49 q51 _ (Tropic.Mag.negUnit _ _ _ q385)) 2) :);
       have q634 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q49 q51 _ q438) _ q633 :); have q635 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q49 q51 _ (@Tropic.Mag.times q14 q49 q51 _
       (@Tropic.Mag.ofUnit q14 q49 q51 _ q88) 2) _ (@Tropic.Mag.ofUnit q14 q49 q51 _ q166)) _ q634 :); have q636 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q14 q49 q51 _ (@Tropic.Mag.strong q14 q49 q51 q20 q17 _
       (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) q15 _ (Tropic.spot_intro q14 q49 12 q15 97 rfl rfl) q98 q19) 2) _ (@Tropic.Mag.plus q14 q49 q51 _ (@Tropic.Mag.times q14 q49 q51 _ (@Tropic.Mag.weak q14 q49 q51 q52 q15 _
       (Tropic.spot_intro q14 q49 12 q15 97 rfl rfl) q35 _ (Tropic.spot_intro q14 q49 13 q35 97 rfl rfl) q341 (Tropic.Step.cmp_z _ _ _ _ q98) (Tropic.Mag.twoMark q14 q51)) 2) _ (@Tropic.Mag.weak q14 q49 q51 q52 q27 _
       (Tropic.spot_intro q14 q49 8 q27 97 rfl rfl) q28 _ (Tropic.spot_intro q14 q49 5 q28 97 rfl rfl) q627 q76 (Tropic.Mag.twoMark q14 q51))) :); have q637 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q14 q49 q51 _
       (@Tropic.Mag.weak q14 q49 q51 q52 q30 _ (Tropic.spot_intro q14 q49 6 q30 97 rfl rfl) q29 _ (Tropic.spot_intro q14 q49 14 q29 97 rfl rfl) (Classical.byContradiction q467) q435 (Tropic.Mag.twoMark q14 q51)) 2) _
       (@Tropic.Mag.plus q14 q49 q51 _ (@Tropic.Mag.times q14 q49 q51 _ (@Tropic.Mag.weak q14 q49 q51 q52 q35 _ (Tropic.spot_intro q14 q49 13 q35 97 rfl rfl) q33 _ (Tropic.spot_intro q14 q49 10 q33 97 rfl rfl)
       (Classical.byContradiction q383) q342 (Tropic.Mag.twoMark q14 q51)) 2) _ (@Tropic.Mag.times q14 q49 q51 _ (@Tropic.Mag.weak q14 q49 q51 q52 q29 _ (Tropic.spot_intro q14 q49 14 q29 97 rfl rfl) q34 _
       (Tropic.spot_intro q14 q49 11 q34 97 rfl rfl) (Classical.byContradiction q502) q503 (Tropic.Mag.twoMark q14 q51)) 2)) :); have q638 := (Tropic.Mag.plus _ _ _ _ q635 _ (Tropic.Mag.plus _ _ _ _ q636 _ q637) :);
       have q639 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q49 5 q28 97 rfl rfl) _ _ (Tropic.spot_intro q14 q49 4 q17 97 rfl rfl) q60 (Tropic.Step.cmp_link _ q52 _ _ q627 q76) _ q638 (@Tropic.checked q14 q49 _ 97 rfl
       (@Eq.refl Bool true)) :); have q645 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q57 q639) q644 :); (Tropic.Mag.finish _ _ q645 :)
     exact Classical.byContradiction q646)
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4
     have q3 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
     have q4 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q3
     have q5 := @instHFiniteProdObj _ _ qi2 q4
     have q6 := @testable_prod _ _ instTestableLevel instTestableJog
     have q7 := @testable_prod _ _ qi3 (@testable_prod _ _ instTestableThrow q6)
     have q8 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
     have q9 := @instNonemptyElProdObj _ _ instNonemptyElThrow q8
     have q10 := @instNonemptyElProdObj _ _ qi4 q9
     have q13 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q14 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 }
     let q15 := Q 503500000
     let q16 := Tropic.Step.one q14
     have q17 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 510000000 rfl
     let q18 := Q 506000000
     have q19 := @Iff.mp _ (¬Tropic.Cmp q14 q18 (Q 510000000) q16) (@Iff.refl _) (Q_gap q17)
     have q20 := Tropic.Step.cmp_link q14 (Scale.v G) (Q 510000000) q16 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q19)
     let q21 := Scale.R.val (Scale.res G δ)
     let q22 := Tropic.Step.cost q14 q21
     let q23 := Q 503500002
     let q27 := Scale.R.val (Scale.res G q18)
     let q30 := q18 - q27
     have q33 := Tropic.Mag.rootMark q14 (Tropic.Mag.join q14 (Tropic.Mag.join q14 q18 (Scale.v G)) q15)
     have q34 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q33)
     have q40 := fun (q38 : Tropic.Good q14 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q14 true true q15) (Tropic.Op.ltNot q14 (Tropic.Step.zero q14) q15) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q14 q15 true q38)
     let q41 := Tropic.Step.two q14
     have q43 := Tropic.Mag.twoMark q14 (Tropic.Mag.join q14 (Tropic.Mag.join q14 q18 (Scale.v G)) q15)
     have q48 := @Nat.le_of_ble_eq_true (Nat.succ 503500000) 506000000 rfl
     have q49 := @Iff.mp _ (¬Tropic.Cmp q14 q15 q18 q16) (@Iff.refl _) (Q_gap q48)
     have q64 := @Nat.le_of_ble_eq_true (Nat.succ 503500002) 510000000 rfl
     let q65 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q13 }
     let q66 := Tropic.Step.one q65
     have q67 := @Iff.mp _ (¬Tropic.Cmp q65 q23 (Q 510000000) q66) (@Iff.refl _) (Q_gap q64)
     have q68 := Tropic.Step.cmp_link q65 (Scale.v G) (Q 510000000) q66 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q67)
     have q69 := Tropic.spot_intro q65 ({ base := 7, env := Tropic.fork q65 1 (Tropic.fork q65 0 (fun h => q66) fun h => Q 510000000) (Tropic.fork q65 2 (fun h => q23) fun h => Tropic.Step.cost q65 q23) }) 0 q66 7 rfl rfl
     have q70 := Tropic.spot_intro q65 ({ base := 7, env := Tropic.fork q65 1 (Tropic.fork q65 0 (fun h => q66) fun h => Q 510000000) (Tropic.fork q65 2 (fun h => q23) fun h => Tropic.Step.cost q65 q23) }) 1 (Q 510000000) 7 rfl rfl
     have q71 := Tropic.Mag.weak _ _ _ _ _ _ q70 _ _ q69 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q67) (@Tropic.Mag.rightMark q65 _ q23 _ (@Tropic.Mag.rootMark q65 _))
     have q72 := Tropic.checked q65 ({ base := 7, env := Tropic.fork q65 1 (Tropic.fork q65 0 (fun h => q66) fun h => Q 510000000) (Tropic.fork q65 2 (fun h => q23) fun h => Tropic.Step.cost q65 q23) }) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
     have q73 := Tropic.Mag.forceOut _ _ _ _ _ _ q69 _ _ q70 q67 q68 _ q71 q72
     let q75 := Tropic.Step.zero q65
     have q77 := fun (q74 : Tropic.Good q65 false false q23) => @Iff.mp (0 < q23) (¬Tropic.Good q65 true true q23) (Tropic.Op.ltNot q65 q75 q23) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q65 q23 true q74)
     let q78 := Tropic.Step.two q65
     have q79 := Tropic.spot_intro q65 ({ base := 7, env := Tropic.fork q65 1 (Tropic.fork q65 0 (fun h => q66) fun h => Q 510000000) (Tropic.fork q65 2 (fun h => q23) fun h => Tropic.Step.cost q65 q23) }) 2 q23 7 rfl rfl
     have q80 := Tropic.spot_intro q65 ({ base := 7, env := Tropic.fork q65 1 (Tropic.fork q65 0 (fun h => q66) fun h => Q 510000000) (Tropic.fork q65 2 (fun h => q23) fun h => Tropic.Step.cost q65 q23) }) 3
       (Tropic.Step.cost q65 q23) 7 rfl rfl
     have q81 := Tropic.Mag.twoMark q65 (Tropic.Mag.join q65 q23 (Scale.v G))
     have q82 := Tropic.Mag.weak _ _ _ q78 _ _ q79 _ _ q80 (Tropic.Step.cost_lb q65 q23) q77 q81
     have q83 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q65 _ _ q23 _ (@Tropic.spot_intro q65 _ 3 _ 7 rfl rfl) (@Tropic.Mag.leftMark q65 _ q23 _ (@Tropic.Mag.rootMark q65 _))) _ q82
     have q84 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q65 _ _ _ (@Tropic.Mag.ofOne q65 _ _ q69)) _ q83
     have q87 := fun (q63 : ¬Scale.Mod G q23) => have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _ q69 _ _ (@Tropic.spot_intro q65 _ 2 q23 7 rfl rfl) q63 q68 _ q84 (@Tropic.checked q65 _ _ 7 rfl rfl) :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q73 q85) :)
     have q89 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q92 := fun (q90 : Tropic.Good q65 false false q66) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q90)
     let q93 := Q 504000000
     have q94 := Tropic.spot_intro q65 ({ base := 15, env := Tropic.fork q65 2 (Tropic.fork q65 0 (fun h => q66) (Tropic.fork q65 1 (fun h => q93) fun h => Tropic.Step.cost q65 q23)) (Tropic.fork q65 3 (fun h => q23) (Tropic.fork q65 4
       (fun h => clip / 2) fun h => Tropic.Op.sub q65 q23 (clip / 2))) }) 0 q66 15 rfl rfl
     have q95 := Tropic.Mag.ofUnit _ _ q23 _ (Tropic.Mag.ofOne _ _ _ q94)
     have q96 := Tropic.spot_intro q65 ({ base := 15, env := Tropic.fork q65 2 (Tropic.fork q65 0 (fun h => q66) (Tropic.fork q65 1 (fun h => q93) fun h => Tropic.Step.cost q65 q23)) (Tropic.fork q65 3 (fun h => q23) (Tropic.fork q65 4
       (fun h => clip / 2) fun h => Tropic.Op.sub q65 q23 (clip / 2))) }) 2 (Tropic.Step.cost q65 q23) 15 rfl rfl
     have q97 := Tropic.Mag.marked _ _ _ _ _ q96 (Tropic.Mag.rootMark q65 q23)
     have q99 := Tropic.Op.flipMul q65 q93 (Tropic.Op.inv q65 2) (clip / 2) (Tropic.Op.divRow q65 q93 2)
     have q100 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q65 2)
     have q101 := Tropic.spot_intro q65 ({ base := 15, env := Tropic.fork q65 2 (Tropic.fork q65 0 (fun h => q66) (Tropic.fork q65 1 (fun h => q93) fun h => Tropic.Step.cost q65 q23)) (Tropic.fork q65 3 (fun h => q23) (Tropic.fork q65 4
       (fun h => clip / 2) fun h => Tropic.Op.sub q65 q23 (clip / 2))) }) 4 (clip / 2) 15 rfl rfl
     have q102 := Tropic.spot_intro q65 ({ base := 15, env := Tropic.fork q65 2 (Tropic.fork q65 0 (fun h => q66) (Tropic.fork q65 1 (fun h => q93) fun h => Tropic.Step.cost q65 q23)) (Tropic.fork q65 3 (fun h => q23) (Tropic.fork q65 4
       (fun h => clip / 2) fun h => Tropic.Op.sub q65 q23 (clip / 2))) }) 1 q93 15 rfl rfl
     have q103 := Tropic.Lin.rscale _ _ _ _ q101 _ _ q102 _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q99 q100)
     have q104 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q65 _ _ (@Tropic.Lin.radd q65 _ _ _ (@Tropic.spot_intro q65 _ 5 _ 15 rfl rfl) _ _ q101 q23 _ (@Tropic.spot_intro q65 _ 3 q23 15 rfl rfl) (@Tropic.Op.subRow q65 q23 _))) 2
     have q105 := Tropic.Lin.ofZero _ _ true q93 _ (Tropic.Lin.rzPlus _ _ _ q103 _ q104)
     have q109 := Tropic.spot_intro q65 ({ base := 15, env := Tropic.fork q65 2 (Tropic.fork q65 0 (fun h => q66) (Tropic.fork q65 1 (fun h => q93) fun h => Tropic.Step.cost q65 q23)) (Tropic.fork q65 3 (fun h => q23) (Tropic.fork q65 4
       (fun h => clip / 2) fun h => Tropic.Op.sub q65 q23 (clip / 2))) }) 5 (Tropic.Op.sub q65 q23 (clip / 2)) 15 rfl rfl
     have q112 := Tropic.spot_intro q65 ({ base := 15, env := Tropic.fork q65 2 (Tropic.fork q65 0 (fun h => q66) (Tropic.fork q65 1 (fun h => q93) fun h => Tropic.Step.cost q65 q23)) (Tropic.fork q65 3 (fun h => q23) (Tropic.fork q65 4
       (fun h => clip / 2) fun h => Tropic.Op.sub q65 q23 (clip / 2))) }) 3 q23 15 rfl rfl
     have q117 := @Nat.le_of_ble_eq_true (Nat.succ 503500002) 504000000 rfl
     have q118 := @Iff.mp _ (¬Tropic.Cmp q65 q23 q93 q66) (@Iff.refl _) (Q_gap q117)
     have q122 := Tropic.checked q65 ({ base := 15, env := Tropic.fork q65 2 (Tropic.fork q65 0 (fun h => q66) (Tropic.fork q65 1 (fun h => q93) fun h => Tropic.Step.cost q65 q23)) (Tropic.fork q65 3 (fun h => q23) (Tropic.fork q65 4
       (fun h => clip / 2) fun h => Tropic.Op.sub q65 q23 (clip / 2))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))))) 15 rfl rfl
     have q124 := fun (q88 : ¬q23 ≤ clip / 2) => have q108 := (fun (q106 : ¬Tropic.Good q65 true false (Tropic.Op.sub q65 q23 (clip / 2))) => q88 (@Iff.mpr _ _ (@Tropic.Op.leSub q65 q23 _) (@Tropic.Step.sign_cover q65 _ q106)) :);
       have q110 := (Tropic.Lin.ofGood _ _ _ q93 _ _ _ q109 (Classical.byContradiction q108) :); have q111 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 5)) q110 2 :); have q116 := (fun (q98 : ¬Tropic.Cmp q65 q78 q93 q23) =>
       have q113 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q112 q98) 2 :); have q114 := (Tropic.Lin.plus _ _ _ _ _ q105 _
       (Tropic.Lin.plus _ _ _ _ _ q113 _ q111) :); (Tropic.Lin.finish q65 ({ base := 15, env := Tropic.fork q65 2 (Tropic.fork q65 0 (fun h => q66) (Tropic.fork q65 1 (fun h => q93) fun h => Tropic.Step.cost q65 q23)) (Tropic.fork q65 3
       (fun h => q23) (Tropic.fork q65 4 (fun h => clip / 2) fun h => Tropic.Op.sub q65 q23 (clip / 2))) }) true q93 true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro q65 _ 1 q93 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 4)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) 2)
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 2))) q114 0 (@Tropic.checked q65 _ _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q65 q75 q93) (@And.left _ _ (@Q_large _))) :) :);
       have q119 := (Tropic.Mag.weak _ _ _ _ _ _ q102 _ _ q112 (Classical.byContradiction q116) (Tropic.Step.cmp_z _ _ _ _ q118) (Tropic.Mag.twoMark q65 q23) :); have q120 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q65 _ q23 q78 q23 _
       (@Tropic.spot_intro q65 _ 3 q23 15 rfl rfl) _ _ q96 (Tropic.Step.cost_lb q65 q23) q77 (@Tropic.Mag.twoMark q65 q23)) _ q119 :); have q121 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q95 _ q97) _ q120 :);
       have q123 := (Tropic.Mag.forceOut _ _ _ _ _ _ q94 _ _ q102 q118 q92 _ q121 q122 :); (Tropic.Mag.finish _ _ q123 :)
     have q132 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q14))
     have q137 := of_decide_eq_true (@id (decide (100 ≤ 503500000) = true) rfl)
     have q138 := of_decide_eq_true (@id (decide (503500000 ≤ 509999900) = true) rfl)
     have q143 := fun (q141 : Tropic.Good q65 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q65 true true q15) (Tropic.Op.ltNot q65 q75 q15) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q65 q15 true q141)
     let q144 := Scale.v (QS 503500000)
     have q145 := Tropic.Step.cmp_link q65 q144 q15 q66 (@And.right _ _ (@QS_cmp _)) q143
     have q173 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q14))
     have q206 := fun (q204 : Tropic.Good q14 false false q22) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q204)
     have q213 := Tropic.Mag.twoMark q14 (Tropic.Mag.join q14 q27 q15)
     have q228 := Tropic.Mag.rootMark q14 (Tropic.Mag.join q14 q18 (Scale.v G))
     have q230 := Tropic.Mag.twoMark q14 (Tropic.Mag.join q14 q18 (Scale.v G))
     have q264 : (∀ (q1 : NSA.Obj.El Pairing), Much (dGoal G) (burn (Deck.X d q1 plus) clip) 1) := fun (q1 : NSA.Obj.El Pairing) => let q11 := (burn (Deck.X d q1 plus) clip :); let q24 := (smoke (X z {q1}) q23 :); let q25 := (@max
       (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (q11 - q24)) (@Scale.R.val G 0) :); let q26 := (Scale.R.val q11 :); let q28 := (Scale.R.val q24 :); let q29 := (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
       (@Scale.R.val G 0) q28 :); let q31 : (Tropic.Basis q14) := (({ base := 15, env := Tropic.fork q14 8 (Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => δ - q21) fun h => q16) (Tropic.fork q14 2 (fun h => q22) fun h =>
                                                                        q21)) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => Q 510000000) fun h => q15) (Tropic.fork q14 6 (fun h => Tropic.Step.cost q14 q15) (Tropic.fork q14 7 (fun h =>
                                                                        q18) fun h => Tropic.Step.cost q14 q18)))) (Tropic.fork q14 13 (Tropic.fork q14 10 (Tropic.fork q14 9 (fun h => q25) fun h => q26) (Tropic.fork q14 11 (fun h =>
       Tropic.Step.cost q14 q27) (Tropic.fork q14 12 (fun h => q27) fun h => q26 - q28))) (Tropic.fork q14 15 (Tropic.fork q14 14 (fun h => q28) fun h => Tropic.Op.sub q14 q25 (q26 - q28)) (Tropic.fork q14 16 (fun h => q29)
       (Tropic.fork q14 17 (fun h => Tropic.Step.zero q14) fun h => q30)))) } : (Tropic.Basis q14)) :); have q32 := (Tropic.spot_intro q14 q31 4 (Q 510000000) 15 rfl rfl :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _ q32 _ _
       (Tropic.spot_intro q14 q31 1 q16 15 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q19) q34 :); have q36 := (Tropic.checked q14 q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) 15 rfl rfl :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q14 q31 1 q16 15 rfl rfl) _ _ q32 q19 q20 _ q35 q36 :); have q42 := (Tropic.spot_intro q14 q31 6 (Tropic.Step.cost q14 q15) 15 rfl rfl :); have q44 := (Tropic.Mag.weak _ _ _ q41 _ _
       (Tropic.spot_intro q14 q31 5 q15 15 rfl rfl) _ _ q42 (Tropic.Step.cost_lb q14 q15) q40 q43 :); have q45 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q14 q31 _ q15 _ (@Tropic.spot_intro q14 q31 6 _ 15 rfl rfl)
       (@Tropic.Mag.rightMark q14 _ _ q15 q33)) _ q44 :); have q46 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q31 _ _ (@Tropic.Mag.ofOne q14 q31 _ (Tropic.spot_intro q14 q31 1 q16 15 rfl rfl))) _ q45 :);
       have q50 := (Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q14 q31 7 q18 15 rfl rfl) _ _ (@Tropic.spot_intro q14 q31 8 _ 15 rfl rfl) (Tropic.Step.cost_lb q14 q18) (Tropic.Step.cmp_z _ _ _ _ q49) q43 :);
       have q51 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q14 q31 _ q18 _ (@Tropic.spot_intro q14 q31 8 _ 15 rfl rfl) (@Tropic.Mag.leftMark q14 _ q18 _ (Tropic.Mag.leftMark _ _ _ _ q33))) _ q50 :); have q52 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q14 q31 _ _ (@Tropic.Mag.ofOne q14 q31 _ (Tropic.spot_intro q14 q31 1 q16 15 rfl rfl))) _ q51 :); have q53 := (Tropic.checked q14 q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))))) 15 rfl rfl :); have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q31 1 q16 15 rfl rfl) _ _ (Tropic.spot_intro q14 q31 7 q18 15 rfl rfl) q49 q20 _ q52 q53 :);
       have q56 := (fun (q12 : ¬Tropic.Cmp q14 (Scale.v G) q15 q16) => have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q31 1 q16 15 rfl rfl) _ _ (Tropic.spot_intro q14 q31 5 q15 15 rfl rfl) q12 q20 _ q46
       (@Tropic.checked q14 q31 _ 15 rfl rfl) :); have q55 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q37 q47) q54 :); (Tropic.Mag.finish _ _ q55 :) :); have q57 := (Tropic.Op.impApp _ _ (@Scale.res_approx G δ)
       (Classical.byContradiction q56) :); have q58 := (@Iff.mp _ (¬Tropic.Cmp q14 (Scale.v G) q16 (δ - q21)) (@Iff.refl _) q57 :); have q60 := (Tropic.Lin.ofZero _ _ false q21 _ (@Tropic.Lin.rzNeg q14 q31 _ (@Tropic.Lin.radd q14 q31 _ _
       (@Tropic.spot_intro q14 q31 0 _ 15 rfl rfl) q21 _ (Tropic.spot_intro q14 q31 3 q21 15 rfl rfl) q15 _ (Tropic.spot_intro q14 q31 5 q15 15 rfl rfl) (@Tropic.Op.subRow q14 q15 q21))) :);
       have q125 := (@soot_bound _ qi1 _ _ _ _ qi2 qi3 qi4 pos _ _ base q1 _ _ (Classical.byContradiction q87) (Classical.byContradiction q124) :); have q127 := (fun (q62 : Tropic.Cmp q14 q27 q16 q25) => Iff.mp (@Iff.refl _) q125
       (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q62) :); have q129 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q14 q31 _ (@Tropic.Lin.radd q14 q31 _ _ (@Tropic.spot_intro q14 q31 15 _ 15 rfl rfl) _ _
       (@Tropic.spot_intro q14 q31 13 _ 15 rfl rfl) q25 _ (Tropic.spot_intro q14 q31 9 q25 15 rfl rfl) (@Tropic.Op.subRow q14 q25 _))) _ (@Tropic.Lin.rzNeg q14 q31 _ (@Tropic.Lin.radd q14 q31 q29 _
       (@Tropic.spot_intro q14 q31 16 q29 15 rfl rfl) q28 _ (@Tropic.spot_intro q14 q31 14 q28 15 rfl rfl) _ _ (@Tropic.spot_intro q14 q31 17 _ 15 rfl rfl) (@Tropic.Op.subRow q14 _ q28))) :); have q130 := (Tropic.Lin.rzPlus _ _ _
       (@Tropic.Lin.radd q14 q31 _ _ (@Tropic.spot_intro q14 q31 13 _ 15 rfl rfl) q28 _ (@Tropic.spot_intro q14 q31 14 q28 15 rfl rfl) q26 _ (Tropic.spot_intro q14 q31 10 q26 15 rfl rfl) (@Tropic.Op.subRow q14 q26 q28)) _ q129 :);
       have q131 := (Tropic.spot_intro q14 q31 17 (Tropic.Step.zero q14) 15 rfl rfl :); have q133 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q26 _ q130) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17)))
       (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q131 q132) :); let q140 := (hnatCast (α := ℝ) (HFinset.card (ink {q1})) :); have q147 := (Tropic.Op.subRow q65 q140 (hnatCast (α := ℝ) (HFinset.card {q1})) :); have q148 := (Tropic.spot_intro q65
       ({ base := 11, env := Tropic.fork q65 1 (Tropic.fork q65 0 (fun h => q66) fun h => q140) (Tropic.fork q65 2 (fun h => Tropic.Op.sub q65 q140 (hnatCast (α := ℝ) (HFinset.card {q1}))) (Tropic.fork q65 3 (fun h => hnatCast (α := ℝ)
       (HFinset.card {q1})) fun h => Tropic.Op.sub q65 (hnatCast (α := ℝ) (HFinset.card {q1})) q66)) }) 2 (Tropic.Op.sub q65 q140 (hnatCast (α := ℝ) (HFinset.card {q1}))) 11 rfl rfl :); have q149 := (Tropic.spot_intro q65
       ({ base := 11, env := Tropic.fork q65 1 (Tropic.fork q65 0 (fun h => q66) fun h => q140) (Tropic.fork q65 2 (fun h => Tropic.Op.sub q65 q140 (hnatCast (α := ℝ) (HFinset.card {q1}))) (Tropic.fork q65 3 (fun h => hnatCast (α := ℝ)
       (HFinset.card {q1})) fun h => Tropic.Op.sub q65 (hnatCast (α := ℝ) (HFinset.card {q1})) q66)) }) 3 (hnatCast (α := ℝ) (HFinset.card {q1})) 11 rfl rfl :); have q150 := (Tropic.spot_intro q65
       ({ base := 11, env := Tropic.fork q65 1 (Tropic.fork q65 0 (fun h => q66) fun h => q140) (Tropic.fork q65 2 (fun h => Tropic.Op.sub q65 q140 (hnatCast (α := ℝ) (HFinset.card {q1}))) (Tropic.fork q65 3 (fun h => hnatCast (α := ℝ)
       (HFinset.card {q1})) fun h => Tropic.Op.sub q65 (hnatCast (α := ℝ) (HFinset.card {q1})) q66)) }) 1 q140 11 rfl rfl :); have q151 := (Tropic.Lin.radd _ _ _ _ q148 _ _ q149 _ _ q150 q147 :); have q152 := (Tropic.Op.subRow q65 (hnatCast
       (α := ℝ) (HFinset.card {q1})) q66 :); have q153 := (Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q65 _ 4 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q65 _ 0 q66 11 rfl rfl) _ _ q149 q152 :); have q154 := (Tropic.Lin.ofZero _ _ true q140 _
       (Tropic.Lin.rzPlus _ _ _ q151 _ q153) :); have q155 := (Tropic.spot_intro q65 ({ base := 11, env := Tropic.fork q65 1 (Tropic.fork q65 0 (fun h => q66) fun h => q140) (Tropic.fork q65 2 (fun h => Tropic.Op.sub q65 q140 (hnatCast
       (α := ℝ) (HFinset.card {q1}))) (Tropic.fork q65 3 (fun h => hnatCast (α := ℝ) (HFinset.card {q1})) fun h => Tropic.Op.sub q65 (hnatCast (α := ℝ) (HFinset.card {q1})) q66)) }) 0 q66 11 rfl rfl :);
       have q157 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q65 q140 _) (@ink_card _)) :); have q158 := (Tropic.spot_intro q65
       ({ base := 11, env := Tropic.fork q65 1 (Tropic.fork q65 0 (fun h => q66) fun h => q140) (Tropic.fork q65 2 (fun h => Tropic.Op.sub q65 q140 (hnatCast (α := ℝ) (HFinset.card {q1}))) (Tropic.fork q65 3 (fun h => hnatCast (α := ℝ)
       (HFinset.card {q1})) fun h => Tropic.Op.sub q65 (hnatCast (α := ℝ) (HFinset.card {q1})) q66)) }) 4 (Tropic.Op.sub q65 (hnatCast (α := ℝ) (HFinset.card {q1})) q66) 11 rfl rfl :); have q159 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _
       (@Tropic.Op.eqSub q65 _ q66) (@reads_one q1)) :); have q160 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofGood _ _ _ q140 _ _ _ q148 q157) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 4))) (Tropic.Lin.ofGood _ _ _ q140 _ _ _ q158 q159) :); have q168 := (fun (q139 : ¬Scale.Mod (QS 503500000) q140) => have q163 := (fun (q161 : Tropic.Good q65 true true q140) =>
       have q162 := (Tropic.Step.sign_zero q65 q140 (trop_hnatCast (HFinset.card (ink {q1}))) q161 :); (Tropic.Step.cmp_z q65 q144 q140 q66 q139 q162 :) :); have q165 := (fun (q146 : ¬Tropic.Cmp q65 q78 q140 q66) =>
       have q156 := (Tropic.Lin.plus _ _ _ _ _ q154 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q155 q146) :); (Tropic.Lin.finish q65
       ({ base := 11, env := Tropic.fork q65 1 (Tropic.fork q65 0 (fun h => q66) fun h => q140) (Tropic.fork q65 2 (fun h => Tropic.Op.sub q65 q140 (hnatCast (α := ℝ) (HFinset.card {q1}))) (Tropic.fork q65 3 (fun h => hnatCast (α := ℝ)
       (HFinset.card {q1})) fun h => Tropic.Op.sub q65 (hnatCast (α := ℝ) (HFinset.card {q1})) q66)) }) true q140 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q65 _ 1 q140 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Lin.plus _ _ _ _ _ q156 _ q160) 0 (@Tropic.checked q65 _ _ 11 rfl rfl) q163 :) :); have q166 := (Tropic.Mag.weak _ _ _ _ _ _ q150 _ _ q155
       (Classical.byContradiction q165) (Tropic.Step.cmp_z q65 q144 q140 q66 q139) (Tropic.Mag.twoMark q65 q144) :); have q167 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q65 _ 0 q66 11 rfl rfl) _ _
       (@Tropic.spot_intro q65 _ 1 q140 11 rfl rfl) q139 q145 _ q166 (@Tropic.checked q65 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q167 :) :); have q169 := (@soot _ _ _ _ _ qi2 qi3 qi4 pos z _ _ q137 q138
       (Classical.byContradiction q168) :); have q171 := (fun (q136 : Tropic.Cmp q14 q21 q16 q28) => Iff.mp (@Iff.refl _) q169 (@Iff.mpr _ _ (@RTrop.grow G _ _ q24) q136) :); have q189 := (Tropic.Lin.ofGood _ _ true q26 false _ _
       (@Tropic.spot_intro q14 q31 15 _ 15 rfl rfl) (@Tropic.Op.maxX q14 _ _) :); have q193 := (@burn_nn G κ C (Tray.lab (tray z)) (Deck.X d q1 plus) clip :); have q194 := (@Iff.mp _ (Tropic.Good q14 true false q26)
       (@RTrop.le G 0 q11) q193 :); have q202 := (Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q14 q31 1 q16 15 rfl rfl) :); have q203 := (Tropic.Mag.ofUnit _ _ q27 _ (Tropic.Mag.negUnit _ _ _ q202) :); have q221 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q14 q31 _ _ q202) _ (@Tropic.Mag.marked q14 q31 _ q27 _ (@Tropic.spot_intro q14 q31 11 _ 15 rfl rfl) (@Tropic.Mag.leftMark q14 _ q27 q15 (@Tropic.Mag.rootMark q14 _))) :);
       have q226 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q31 1 q16 15 rfl rfl) _ _ q32 q19 q20 _ (@Tropic.Mag.weak q14 q31 _ _ _ _ q32 q16 _ (Tropic.spot_intro q14 q31 1 q16 15 rfl rfl) (@tall _ qi1)
       (Tropic.Step.cmp_z _ _ _ _ q19) (@Tropic.Mag.rightMark q14 _ q18 _ (@Tropic.Mag.rootMark q14 _))) q36 :); have q227 := (Tropic.spot_intro q14 q31 8 (Tropic.Step.cost q14 q18) 15 rfl rfl :);
       have q229 := (Tropic.Mag.marked _ _ _ _ _ q227 (Tropic.Mag.leftMark _ _ _ _ q228) :); have q231 := (Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q14 q31 7 q18 15 rfl rfl) _ _ q227 (Tropic.Step.cost_lb q14 q18)
       (Tropic.Step.cmp_z _ _ _ _ q49) q230 :); have q232 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q31 _ _ q202) _ (Tropic.Mag.plus _ _ _ _ q229 _ q231) :); have q235 := (fun (q225 : ¬Tropic.Cmp q14 (Scale.v G) q18 q16) =>
       have q233 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q31 1 q16 15 rfl rfl) _ _ (Tropic.spot_intro q14 q31 7 q18 15 rfl rfl) q225 q20 _ q232 q53 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q226 q233) :) :);
       have q236 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q18) (Classical.byContradiction q235) :); have q237 := (@Iff.mp _ (¬Tropic.Cmp q14 (Scale.v G) q16 q30) (@Iff.refl _) q236 :); have q239 := (Tropic.Mag.strong _ _
       (Scale.v G) _ _ _ (Tropic.spot_intro q14 q31 1 q16 15 rfl rfl) _ _ (Tropic.spot_intro q14 q31 7 q18 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q20 :); have q242 := (fun
       (q224 : Tropic.Promo q14 true q18 q30) => have q238 := (Tropic.Step.cmp_link _ q41 _ _ (Tropic.Step.promo_cmp _ _ _ _ q224) (Tropic.Step.cmp_z _ _ _ _ q49) :); have q240 := (Tropic.Mag.weak _ _ _ q41 _ _
       (Tropic.spot_intro q14 q31 7 q18 15 rfl rfl) _ _ (Tropic.spot_intro q14 q31 18 q30 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q224) (Tropic.Step.cmp_z _ _ _ _ q49) (Tropic.Mag.twoMark q14 (Scale.v G)) :);
       have q241 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q31 18 q30 15 rfl rfl) _ _ (Tropic.spot_intro q14 q31 1 q16 15 rfl rfl) q237 q238 _ (Tropic.Mag.plus _ _ _ _ q239 _ q240) (@Tropic.checked q14 q31 _ 15 rfl rfl) :);
       (Tropic.Mag.finish _ _ q241 :) :); have q243 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q31 18 q30 15 rfl rfl) q242 :); have q247 := (fun (q222 : ¬Tropic.Promo q14 true q18 q27) =>
       have q223 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q31 12 q27 15 rfl rfl) q222 :); have q244 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) q223 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 15 18))) q243 :); have q245 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 q31 _ q18 _ (@Tropic.Lin.radd q14 q31 q30 _ (@Tropic.spot_intro q14 q31 18 q30 15 rfl rfl) q27 _
       (Tropic.spot_intro q14 q31 12 q27 15 rfl rfl) q18 _ (Tropic.spot_intro q14 q31 7 q18 15 rfl rfl) (@Tropic.Op.subRow q14 q18 q27))) _ q244 :); (Tropic.Lin.finish q14 q31 true q18 true (Tropic.Pack.spot (Nat.pow 15 7))
       (Tropic.spot_intro q14 q31 7 q18 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 18)) (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 18))))) q245 0 (@Tropic.checked q14 q31 _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q14 _ q18) (@And.left _ _
       (@Q_large _))) :) :); have q248 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q247) :); have q249 := (Tropic.Step.cmp_link _ q41 _ _ q248 (Tropic.Step.cmp_z _ _ _ _ q49) :); have q250 := (Tropic.Mag.weak _ _ _ q41 _ _
       (Tropic.spot_intro q14 q31 12 q27 15 rfl rfl) _ _ (@Tropic.spot_intro q14 q31 11 _ 15 rfl rfl) (Tropic.Step.cost_lb q14 q27) q249 q213 :); have q251 := (Tropic.Mag.plus _ _ _ _ q250 _ (@Tropic.Mag.weak q14 q31 _ q41 q18 _
       (Tropic.spot_intro q14 q31 7 q18 15 rfl rfl) q27 _ (Tropic.spot_intro q14 q31 12 q27 15 rfl rfl) q248 (Tropic.Step.cmp_z _ _ _ _ q49) q213) :); have q252 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q14 q31 1 q16 15 rfl rfl) _ _ (Tropic.spot_intro q14 q31 7 q18 15 rfl rfl) q49 q20 _ (Tropic.Mag.plus _ _ _ _ q221 _ q251) (@Tropic.checked q14 q31 _ 15 rfl rfl) :); have q263 := (fun (q2 : ¬Much
       (dGoal G) q11 1) => have q180 := (fun (q179 : ¬Grow (dGoal G) 1 q11) => q2 (@Iff.mpr _ _ (@Iff.refl _) q179) :); have q181 := (@Iff.mp _ (Tropic.Cmp q14 q21 q16 q26) (@RTrop.grow G (dGoal G) 1 q11)
       (Classical.byContradiction q180) :); have q184 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q31 1 q16 15 rfl rfl) _ _ (Tropic.spot_intro q14 q31 10 q26 15 rfl rfl) q181 q20 (Tropic.Mag.rootMark q14 q21) :);
       have q187 := (fun (q135 : Tropic.Promo q14 false q26 q29) => have q178 := (fun (q172 : ¬Tropic.Cmp q14 q41 q29 q28) => have q174 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q31 14 q28 15 rfl rfl) q172 :);
       have q175 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 17)) (Tropic.Lin.ofGood _ _ _ q29 _ _ _ q131 q173) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14))) q174 :); have q176 := (Tropic.Lin.plus _ _ _ _ _
       (@Tropic.Lin.ofZero q14 q31 _ q29 _ (@Tropic.Lin.radd q14 q31 q29 _ (Tropic.spot_intro q14 q31 16 q29 15 rfl rfl) q28 _ (Tropic.spot_intro q14 q31 14 q28 15 rfl rfl) _ _ q131 (@Tropic.Op.subRow q14 _ q28))) _ q175 :);
       (Tropic.Lin.finish q14 q31 true q29 false (Tropic.Pack.spot (Nat.pow 15 16)) (Tropic.spot_intro q14 q31 16 q29 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 16)) (Tropic.Pack.spot
       (Nat.pow 15 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14))))) q176 0 (@Tropic.checked q14 q31 _ 15 rfl rfl)
       (Tropic.Step.promo_sign _ _ _ _ q135) :) :); have q182 := (Tropic.Step.cmp_link _ q41 _ _ (Tropic.Step.promo_cmp _ _ _ _ q135) (Tropic.Step.cmp_link _ _ _ _ q181 q20) :); have q183 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q178) q182 :); have q185 := (Tropic.Mag.plus _ _ _ _ q184 _ (@Tropic.Mag.plus q14 q31 q21 _ (@Tropic.Mag.weak q14 q31 q21 q41 q26 _ (Tropic.spot_intro q14 q31 10 q26 15 rfl rfl) q29 _
       (Tropic.spot_intro q14 q31 16 q29 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q135) (Tropic.Step.cmp_link _ _ _ _ q181 q20) (@Tropic.Mag.twoMark q14 q21)) _ (@Tropic.Mag.weak q14 q31 q21 q41 q29 _
       (Tropic.spot_intro q14 q31 16 q29 15 rfl rfl) q28 _ (Tropic.spot_intro q14 q31 14 q28 15 rfl rfl) (Classical.byContradiction q178) q182 (@Tropic.Mag.twoMark q14 q21))) :); have q186 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q14 q31 14 q28 15 rfl rfl) _ _ (Tropic.spot_intro q14 q31 1 q16 15 rfl rfl) q171 q183 _ q185 (@Tropic.checked q14 q31 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q186 :) :);
       have q188 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q31 16 q29 15 rfl rfl) q187 :); have q190 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 15)) q189 (Tropic.Pack.spot (Nat.pow 15 16)) q188 :);
       have q196 := (fun (q192 : Tropic.Good q14 true true q26) => Tropic.Step.cmp_link _ _ _ _ q181 q20 (Tropic.Step.sign_zero _ _ q194 q192) :); have q198 := (fun (q128 : ¬Tropic.Promo q14 true q26 q25) =>
       have q134 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q31 9 q25 15 rfl rfl) q128 :); have q191 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) q134 _ q190 :);
       (Tropic.Lin.finish q14 q31 true q26 true (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.spot_intro q14 q31 10 q26 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 15)) (Tropic.Pack.spot
       (Nat.pow 15 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 16)) (Tropic.Pack.spot (Nat.pow 15 14))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 17))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 15)) (Tropic.Pack.spot
       (Nat.pow 15 16))))) (Tropic.Lin.plus _ _ _ _ _ q133 _ q191) 0 (@Tropic.checked q14 q31 _ 15 rfl rfl) q196 :) :); have q199 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q198) :);
       have q200 := (Tropic.Step.cmp_link _ q41 _ _ q199 (Tropic.Step.cmp_link _ _ _ _ q181 q20) :); have q210 := (Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q14 q31 10 q26 15 rfl rfl) _ _
       (Tropic.spot_intro q14 q31 9 q25 15 rfl rfl) q199 (Tropic.Step.cmp_link _ _ _ _ q181 q20) (Tropic.Mag.twoMark q14 q27) :); have q212 := (fun (q201 : Tropic.Cmp q14 q41 q22 q16) => have q207 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q14 q31 2 q22 15 rfl rfl) _ _ (Tropic.spot_intro q14 q31 1 q16 15 rfl rfl) q201 q206 (Tropic.Mag.twoMark q14 q27) :); have q208 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q31 2 q22 15 rfl rfl) _
       (Tropic.Mag.plus _ _ _ _ q203 _ q207) (@Tropic.checked q14 q31 _ 15 rfl rfl) :); have q209 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q31 1 q16 15 rfl rfl) _ _
       (Tropic.spot_intro q14 q31 10 q26 15 rfl rfl) q181 q20 q208 :); have q211 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q31 9 q25 15 rfl rfl) _ _ (Tropic.spot_intro q14 q31 1 q16 15 rfl rfl) q127 q200 _
       (Tropic.Mag.plus _ _ _ _ q209 _ q210) (@Tropic.checked q14 q31 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q211 :) :); have q214 := (Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q14 q31 2 q22 15 rfl rfl) _ _
       (Tropic.spot_intro q14 q31 3 q21 15 rfl rfl) (Tropic.Step.cost_ub _ _ q212) q206 q213 :); have q215 := (Tropic.Mag.plus _ _ _ _ q214 _ (@Tropic.Mag.marked q14 q31 _ q15 _ q42 (@Tropic.Mag.rightMark q14 _ q27 q15
       (@Tropic.Mag.rootMark q14 _))) :); have q254 := (fun (q61 : Tropic.Cmp q14 q41 q21 q15) => have q216 := (Tropic.Mag.plus _ _ _ _ q215 _ (@Tropic.Mag.plus q14 q31 _ _ (@Tropic.Mag.weak q14 q31 _ q41 q15 _
       (Tropic.spot_intro q14 q31 5 q15 15 rfl rfl) _ _ q42 (Tropic.Step.cost_lb q14 q15) q40 q213) _ (@Tropic.Mag.weak q14 q31 _ q41 q21 _ (Tropic.spot_intro q14 q31 3 q21 15 rfl rfl) q15 _ (Tropic.spot_intro q14 q31 5 q15 15 rfl rfl) q61
       (@Tropic.Step.cmp_link q14 q41 q22 q21 (Tropic.Step.cost_ub _ _ q212) q206) q213)) :); have q217 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q31 2 q22 15 rfl rfl) _ q216 (@Tropic.checked q14 q31 _ 15 rfl rfl) :);
       have q218 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q31 1 q16 15 rfl rfl) _ _ (Tropic.spot_intro q14 q31 10 q26 15 rfl rfl) q181 q20 q217 :); have q219 := (Tropic.Mag.plus _ _ _ _ q218 _
       (@Tropic.Mag.weak q14 q31 _ q41 q26 _ (Tropic.spot_intro q14 q31 10 q26 15 rfl rfl) q25 _ (Tropic.spot_intro q14 q31 9 q25 15 rfl rfl) q199 (Tropic.Step.cmp_link _ _ _ _ q181 q20) q213) :);
       have q220 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q31 9 q25 15 rfl rfl) _ _ (Tropic.spot_intro q14 q31 1 q16 15 rfl rfl) q127 q200 _ q219 (@Tropic.checked q14 q31 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _
       (Tropic.Mag.joinOut _ _ _ _ q220 q252) :) :); have q255 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q14 q31 5 q15 15 rfl rfl) q254 :); have q258 := (Tropic.Step.cmp_link _ q41 _ _
       (Tropic.Step.cost_ub _ _ q212) q206 :); have q260 := (fun (q59 : ¬Tropic.Cmp q14 q41 q21 (δ - q21)) => have q256 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q14 q31 0 (δ - q21) 15 rfl rfl) q59 :);
       have q257 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q255 (Tropic.Pack.spot (Nat.pow 15 0)) q256 :); (Tropic.Lin.finish q14 q31 false q21 true (Tropic.Pack.spot (Nat.pow 15 3))
       (Tropic.spot_intro q14 q31 3 q21 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Lin.plus _ _ _ _ _ q60 _ q257) 0 (@Tropic.checked q14 q31 _ 15 rfl rfl) q258 :) :);
       have q261 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q260) q258 :); have q262 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) q58 q261 _
       (@Tropic.Mag.plus q14 q31 _ _ (@Tropic.Mag.plus q14 q31 _ _ (@Tropic.Mag.ofUnit q14 q31 _ _ (Tropic.Mag.negUnit _ _ _ q202)) _ (@Tropic.Mag.scaleLB q14 q31 _ q21 _ (Tropic.spot_intro q14 q31 2 q22 15 rfl rfl))) _
       (@Tropic.Mag.plus q14 q31 _ _ (@Tropic.Mag.weak q14 q31 _ q41 q22 _ (Tropic.spot_intro q14 q31 2 q22 15 rfl rfl) q21 _ (Tropic.spot_intro q14 q31 3 q21 15 rfl rfl) (Tropic.Step.cost_ub _ _ q212) q206 (Tropic.Mag.twoMark q14
       (Scale.v G))) _ (@Tropic.Mag.weak q14 q31 _ q41 q21 _ (Tropic.spot_intro q14 q31 3 q21 15 rfl rfl) _ _ (Tropic.spot_intro q14 q31 0 (δ - q21) 15 rfl rfl) (Classical.byContradiction q260) q258 (Tropic.Mag.twoMark q14 (Scale.v G)))))
       (@Tropic.checked q14 q31 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q262 :) :); (Classical.byContradiction q263 :)
     exact q264)
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4
     have q3 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
     have q4 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q3
     have q5 := @instHFiniteProdObj _ _ qi2 q4
     have q6 := @testable_prod _ _ instTestableLevel instTestableJog
     have q7 := @testable_prod _ _ qi3 (@testable_prod _ _ instTestableThrow q6)
     have q8 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
     have q9 := @instNonemptyElProdObj _ _ instNonemptyElThrow q8
     have q10 := @instNonemptyElProdObj _ _ qi4 q9
     let q12 := Q 500000000
     have q14 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q15 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q14 }
     let q16 := Tropic.Step.one q15
     have q17 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 510000000 rfl
     let q18 := Q 506000000
     have q19 := @Iff.mp _ (¬Tropic.Cmp q15 q18 (Q 510000000) q16) (@Iff.refl _) (Q_gap q17)
     have q20 := Tropic.Step.cmp_link q15 (Scale.v G) (Q 510000000) q16 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q19)
     let q21 := Scale.R.val (Scale.res G q12)
     let q22 := q12 - q21
     let q23 := Tropic.Step.cost q15 q21
     let q24 := Q 500000002
     let q28 := Scale.R.val (Scale.res G q18)
     let q31 := q18 - q28
     have q34 := Tropic.Mag.rootMark q15 (Tropic.Mag.join q15 (Tropic.Mag.join q15 q18 (Scale.v G)) q12)
     have q35 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q34)
     have q41 := fun (q39 : Tropic.Good q15 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q15 true true q12) (Tropic.Op.ltNot q15 (Tropic.Step.zero q15) q12) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q15 q12 true q39)
     let q42 := Tropic.Step.two q15
     have q44 := Tropic.Mag.twoMark q15 (Tropic.Mag.join q15 (Tropic.Mag.join q15 q18 (Scale.v G)) q12)
     have q49 := @Nat.le_of_ble_eq_true (Nat.succ 500000000) 506000000 rfl
     have q50 := @Iff.mp _ (¬Tropic.Cmp q15 q12 q18 q16) (@Iff.refl _) (Q_gap q49)
     have q65 := @Nat.le_of_ble_eq_true (Nat.succ 500000002) 510000000 rfl
     let q66 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q14 }
     let q67 := Tropic.Step.one q66
     have q68 := @Iff.mp _ (¬Tropic.Cmp q66 q24 (Q 510000000) q67) (@Iff.refl _) (Q_gap q65)
     have q69 := Tropic.Step.cmp_link q66 (Scale.v G) (Q 510000000) q67 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q68)
     have q70 := Tropic.spot_intro q66 ({ base := 7, env := Tropic.fork q66 1 (Tropic.fork q66 0 (fun h => q67) fun h => Q 510000000) (Tropic.fork q66 2 (fun h => q24) fun h => Tropic.Step.cost q66 q24) }) 0 q67 7 rfl rfl
     have q71 := Tropic.spot_intro q66 ({ base := 7, env := Tropic.fork q66 1 (Tropic.fork q66 0 (fun h => q67) fun h => Q 510000000) (Tropic.fork q66 2 (fun h => q24) fun h => Tropic.Step.cost q66 q24) }) 1 (Q 510000000) 7 rfl rfl
     have q72 := Tropic.Mag.weak _ _ _ _ _ _ q71 _ _ q70 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q68) (@Tropic.Mag.rightMark q66 _ q24 _ (@Tropic.Mag.rootMark q66 _))
     have q73 := Tropic.checked q66 ({ base := 7, env := Tropic.fork q66 1 (Tropic.fork q66 0 (fun h => q67) fun h => Q 510000000) (Tropic.fork q66 2 (fun h => q24) fun h => Tropic.Step.cost q66 q24) }) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
     have q74 := Tropic.Mag.forceOut _ _ _ _ _ _ q70 _ _ q71 q68 q69 _ q72 q73
     let q76 := Tropic.Step.zero q66
     have q78 := fun (q75 : Tropic.Good q66 false false q24) => @Iff.mp (0 < q24) (¬Tropic.Good q66 true true q24) (Tropic.Op.ltNot q66 q76 q24) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q66 q24 true q75)
     let q79 := Tropic.Step.two q66
     have q80 := Tropic.spot_intro q66 ({ base := 7, env := Tropic.fork q66 1 (Tropic.fork q66 0 (fun h => q67) fun h => Q 510000000) (Tropic.fork q66 2 (fun h => q24) fun h => Tropic.Step.cost q66 q24) }) 2 q24 7 rfl rfl
     have q81 := Tropic.spot_intro q66 ({ base := 7, env := Tropic.fork q66 1 (Tropic.fork q66 0 (fun h => q67) fun h => Q 510000000) (Tropic.fork q66 2 (fun h => q24) fun h => Tropic.Step.cost q66 q24) }) 3
       (Tropic.Step.cost q66 q24) 7 rfl rfl
     have q82 := Tropic.Mag.twoMark q66 (Tropic.Mag.join q66 q24 (Scale.v G))
     have q83 := Tropic.Mag.weak _ _ _ q79 _ _ q80 _ _ q81 (Tropic.Step.cost_lb q66 q24) q78 q82
     have q84 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q66 _ _ q24 _ (@Tropic.spot_intro q66 _ 3 _ 7 rfl rfl) (@Tropic.Mag.leftMark q66 _ q24 _ (@Tropic.Mag.rootMark q66 _))) _ q83
     have q85 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q66 _ _ _ (@Tropic.Mag.ofOne q66 _ _ q70)) _ q84
     have q88 := fun (q64 : ¬Scale.Mod G q24) => have q86 := (Tropic.Mag.forceOut _ _ _ _ _ _ q70 _ _ (@Tropic.spot_intro q66 _ 2 q24 7 rfl rfl) q64 q69 _ q85 (@Tropic.checked q66 _ _ 7 rfl rfl) :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q74 q86) :)
     have q90 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q93 := fun (q91 : Tropic.Good q66 false false q67) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q91)
     let q94 := Q 501000000
     have q95 := Tropic.spot_intro q66 ({ base := 15, env := Tropic.fork q66 2 (Tropic.fork q66 0 (fun h => q67) (Tropic.fork q66 1 (fun h => q94) fun h => Tropic.Step.cost q66 q24)) (Tropic.fork q66 3 (fun h => q24) (Tropic.fork q66 4
       (fun h => warm / 2) fun h => Tropic.Op.sub q66 q24 (warm / 2))) }) 0 q67 15 rfl rfl
     have q96 := Tropic.Mag.ofUnit _ _ q24 _ (Tropic.Mag.ofOne _ _ _ q95)
     have q97 := Tropic.spot_intro q66 ({ base := 15, env := Tropic.fork q66 2 (Tropic.fork q66 0 (fun h => q67) (Tropic.fork q66 1 (fun h => q94) fun h => Tropic.Step.cost q66 q24)) (Tropic.fork q66 3 (fun h => q24) (Tropic.fork q66 4
       (fun h => warm / 2) fun h => Tropic.Op.sub q66 q24 (warm / 2))) }) 2 (Tropic.Step.cost q66 q24) 15 rfl rfl
     have q98 := Tropic.Mag.marked _ _ _ _ _ q97 (Tropic.Mag.rootMark q66 q24)
     have q100 := Tropic.Op.flipMul q66 q94 (Tropic.Op.inv q66 2) (warm / 2) (Tropic.Op.divRow q66 q94 2)
     have q101 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q66 2)
     have q102 := Tropic.spot_intro q66 ({ base := 15, env := Tropic.fork q66 2 (Tropic.fork q66 0 (fun h => q67) (Tropic.fork q66 1 (fun h => q94) fun h => Tropic.Step.cost q66 q24)) (Tropic.fork q66 3 (fun h => q24) (Tropic.fork q66 4
       (fun h => warm / 2) fun h => Tropic.Op.sub q66 q24 (warm / 2))) }) 4 (warm / 2) 15 rfl rfl
     have q103 := Tropic.spot_intro q66 ({ base := 15, env := Tropic.fork q66 2 (Tropic.fork q66 0 (fun h => q67) (Tropic.fork q66 1 (fun h => q94) fun h => Tropic.Step.cost q66 q24)) (Tropic.fork q66 3 (fun h => q24) (Tropic.fork q66 4
       (fun h => warm / 2) fun h => Tropic.Op.sub q66 q24 (warm / 2))) }) 1 q94 15 rfl rfl
     have q104 := Tropic.Lin.rscale _ _ _ _ q102 _ _ q103 _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q100 q101)
     have q105 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q66 _ _ (@Tropic.Lin.radd q66 _ _ _ (@Tropic.spot_intro q66 _ 5 _ 15 rfl rfl) _ _ q102 q24 _ (@Tropic.spot_intro q66 _ 3 q24 15 rfl rfl) (@Tropic.Op.subRow q66 q24 _))) 2
     have q106 := Tropic.Lin.ofZero _ _ true q94 _ (Tropic.Lin.rzPlus _ _ _ q104 _ q105)
     have q110 := Tropic.spot_intro q66 ({ base := 15, env := Tropic.fork q66 2 (Tropic.fork q66 0 (fun h => q67) (Tropic.fork q66 1 (fun h => q94) fun h => Tropic.Step.cost q66 q24)) (Tropic.fork q66 3 (fun h => q24) (Tropic.fork q66 4
       (fun h => warm / 2) fun h => Tropic.Op.sub q66 q24 (warm / 2))) }) 5 (Tropic.Op.sub q66 q24 (warm / 2)) 15 rfl rfl
     have q113 := Tropic.spot_intro q66 ({ base := 15, env := Tropic.fork q66 2 (Tropic.fork q66 0 (fun h => q67) (Tropic.fork q66 1 (fun h => q94) fun h => Tropic.Step.cost q66 q24)) (Tropic.fork q66 3 (fun h => q24) (Tropic.fork q66 4
       (fun h => warm / 2) fun h => Tropic.Op.sub q66 q24 (warm / 2))) }) 3 q24 15 rfl rfl
     have q118 := @Nat.le_of_ble_eq_true (Nat.succ 500000002) 501000000 rfl
     have q119 := @Iff.mp _ (¬Tropic.Cmp q66 q24 q94 q67) (@Iff.refl _) (Q_gap q118)
     have q123 := Tropic.checked q66 ({ base := 15, env := Tropic.fork q66 2 (Tropic.fork q66 0 (fun h => q67) (Tropic.fork q66 1 (fun h => q94) fun h => Tropic.Step.cost q66 q24)) (Tropic.fork q66 3 (fun h => q24) (Tropic.fork q66 4
       (fun h => warm / 2) fun h => Tropic.Op.sub q66 q24 (warm / 2))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))))) 15 rfl rfl
     have q125 := fun (q89 : ¬q24 ≤ warm / 2) => have q109 := (fun (q107 : ¬Tropic.Good q66 true false (Tropic.Op.sub q66 q24 (warm / 2))) => q89 (@Iff.mpr _ _ (@Tropic.Op.leSub q66 q24 _) (@Tropic.Step.sign_cover q66 _ q107)) :);
       have q111 := (Tropic.Lin.ofGood _ _ _ q94 _ _ _ q110 (Classical.byContradiction q109) :); have q112 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 5)) q111 2 :); have q117 := (fun (q99 : ¬Tropic.Cmp q66 q79 q94 q24) =>
       have q114 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q113 q99) 2 :); have q115 := (Tropic.Lin.plus _ _ _ _ _ q106 _
       (Tropic.Lin.plus _ _ _ _ _ q114 _ q112) :); (Tropic.Lin.finish q66 ({ base := 15, env := Tropic.fork q66 2 (Tropic.fork q66 0 (fun h => q67) (Tropic.fork q66 1 (fun h => q94) fun h => Tropic.Step.cost q66 q24)) (Tropic.fork q66 3
       (fun h => q24) (Tropic.fork q66 4 (fun h => warm / 2) fun h => Tropic.Op.sub q66 q24 (warm / 2))) }) true q94 true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro q66 _ 1 q94 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 4)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) 2)
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 2))) q115 0 (@Tropic.checked q66 _ _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q66 q76 q94) (@And.left _ _ (@Q_large _))) :) :);
       have q120 := (Tropic.Mag.weak _ _ _ _ _ _ q103 _ _ q113 (Classical.byContradiction q117) (Tropic.Step.cmp_z _ _ _ _ q119) (Tropic.Mag.twoMark q66 q24) :); have q121 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q66 _ q24 q79 q24 _
       (@Tropic.spot_intro q66 _ 3 q24 15 rfl rfl) _ _ q97 (Tropic.Step.cost_lb q66 q24) q78 (@Tropic.Mag.twoMark q66 q24)) _ q120 :); have q122 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q96 _ q98) _ q121 :);
       have q124 := (Tropic.Mag.forceOut _ _ _ _ _ _ q95 _ _ q103 q119 q93 _ q122 q123 :); (Tropic.Mag.finish _ _ q124 :)
     have q133 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q15))
     have q138 := of_decide_eq_true (@id (decide (100 ≤ 500000000) = true) rfl)
     have q139 := of_decide_eq_true (@id (decide (500000000 ≤ 509999900) = true) rfl)
     have q144 := fun (q142 : Tropic.Good q66 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q66 true true q12) (Tropic.Op.ltNot q66 q76 q12) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q66 q12 true q142)
     let q145 := Scale.v (QS 500000000)
     have q146 := Tropic.Step.cmp_link q66 q145 q12 q67 (@And.right _ _ (@QS_cmp _)) q144
     have q174 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q15))
     have q207 := fun (q205 : Tropic.Good q15 false false q23) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q205)
     have q214 := Tropic.Mag.twoMark q15 (Tropic.Mag.join q15 q28 q12)
     have q229 := Tropic.Mag.rootMark q15 (Tropic.Mag.join q15 q18 (Scale.v G))
     have q231 := Tropic.Mag.twoMark q15 (Tropic.Mag.join q15 q18 (Scale.v G))
     have q265 : (∀ (q1 : NSA.Obj.El Pairing), Much (wGoal G) (burn (Deck.X d q1 plus) warm) 1) := fun (q1 : NSA.Obj.El Pairing) => let q11 := (burn (Deck.X d q1 plus) warm :); let q25 := (smoke (X z {q1}) q24 :); let q26 := (@max
       (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (q11 - q25)) (@Scale.R.val G 0) :); let q27 := (Scale.R.val q11 :); let q29 := (Scale.R.val q25 :); let q30 := (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
       (@Scale.R.val G 0) q29 :); let q32 : (Tropic.Basis q15) := (({ base := 15, env := Tropic.fork q15 8 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q22) fun h => q16) (Tropic.fork q15 2 (fun h => q23) fun h =>
                                                                        q21)) (Tropic.fork q15 5 (Tropic.fork q15 4 (fun h => Q 510000000) fun h => q12) (Tropic.fork q15 6 (fun h => Tropic.Step.cost q15 q12) (Tropic.fork q15 7 (fun h =>
                                                                        q18) fun h => Tropic.Step.cost q15 q18)))) (Tropic.fork q15 13 (Tropic.fork q15 10 (Tropic.fork q15 9 (fun h => q26) fun h => q27) (Tropic.fork q15 11 (fun h =>
       Tropic.Step.cost q15 q28) (Tropic.fork q15 12 (fun h => q28) fun h => q27 - q29))) (Tropic.fork q15 15 (Tropic.fork q15 14 (fun h => q29) fun h => Tropic.Op.sub q15 q26 (q27 - q29)) (Tropic.fork q15 16 (fun h => q30)
       (Tropic.fork q15 17 (fun h => Tropic.Step.zero q15) fun h => q31)))) } : (Tropic.Basis q15)) :); have q33 := (Tropic.spot_intro q15 q32 4 (Q 510000000) 15 rfl rfl :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _ q33 _ _
       (Tropic.spot_intro q15 q32 1 q16 15 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q19) q35 :); have q37 := (Tropic.checked q15 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) 15 rfl rfl :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q15 q32 1 q16 15 rfl rfl) _ _ q33 q19 q20 _ q36 q37 :); have q43 := (Tropic.spot_intro q15 q32 6 (Tropic.Step.cost q15 q12) 15 rfl rfl :); have q45 := (Tropic.Mag.weak _ _ _ q42 _ _
       (Tropic.spot_intro q15 q32 5 q12 15 rfl rfl) _ _ q43 (Tropic.Step.cost_lb q15 q12) q41 q44 :); have q46 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q15 q32 _ q12 _ (@Tropic.spot_intro q15 q32 6 _ 15 rfl rfl)
       (@Tropic.Mag.rightMark q15 _ _ q12 q34)) _ q45 :); have q47 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 q32 _ _ (@Tropic.Mag.ofOne q15 q32 _ (Tropic.spot_intro q15 q32 1 q16 15 rfl rfl))) _ q46 :);
       have q51 := (Tropic.Mag.weak _ _ _ q42 _ _ (Tropic.spot_intro q15 q32 7 q18 15 rfl rfl) _ _ (@Tropic.spot_intro q15 q32 8 _ 15 rfl rfl) (Tropic.Step.cost_lb q15 q18) (Tropic.Step.cmp_z _ _ _ _ q50) q44 :);
       have q52 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q15 q32 _ q18 _ (@Tropic.spot_intro q15 q32 8 _ 15 rfl rfl) (@Tropic.Mag.leftMark q15 _ q18 _ (Tropic.Mag.leftMark _ _ _ _ q34))) _ q51 :); have q53 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q15 q32 _ _ (@Tropic.Mag.ofOne q15 q32 _ (Tropic.spot_intro q15 q32 1 q16 15 rfl rfl))) _ q52 :); have q54 := (Tropic.checked q15 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))))) 15 rfl rfl :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q32 1 q16 15 rfl rfl) _ _ (Tropic.spot_intro q15 q32 7 q18 15 rfl rfl) q50 q20 _ q53 q54 :);
       have q57 := (fun (q13 : ¬Tropic.Cmp q15 (Scale.v G) q12 q16) => have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q32 1 q16 15 rfl rfl) _ _ (Tropic.spot_intro q15 q32 5 q12 15 rfl rfl) q13 q20 _ q47
       (@Tropic.checked q15 q32 _ 15 rfl rfl) :); have q56 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q38 q48) q55 :); (Tropic.Mag.finish _ _ q56 :) :); have q58 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q12)
       (Classical.byContradiction q57) :); have q59 := (@Iff.mp _ (¬Tropic.Cmp q15 (Scale.v G) q16 q22) (@Iff.refl _) q58 :); have q61 := (Tropic.Lin.ofZero _ _ false q21 _ (@Tropic.Lin.rzNeg q15 q32 _ (@Tropic.Lin.radd q15 q32 q22 _
       (@Tropic.spot_intro q15 q32 0 q22 15 rfl rfl) q21 _ (Tropic.spot_intro q15 q32 3 q21 15 rfl rfl) q12 _ (Tropic.spot_intro q15 q32 5 q12 15 rfl rfl) (@Tropic.Op.subRow q15 q12 q21))) :);
       have q126 := (@soot_bound _ qi1 _ _ _ _ qi2 qi3 qi4 pos _ _ base q1 _ _ (Classical.byContradiction q88) (Classical.byContradiction q125) :); have q128 := (fun (q63 : Tropic.Cmp q15 q28 q16 q26) => Iff.mp (@Iff.refl _) q126
       (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q63) :); have q130 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q15 q32 _ (@Tropic.Lin.radd q15 q32 _ _ (@Tropic.spot_intro q15 q32 15 _ 15 rfl rfl) _ _
       (@Tropic.spot_intro q15 q32 13 _ 15 rfl rfl) q26 _ (Tropic.spot_intro q15 q32 9 q26 15 rfl rfl) (@Tropic.Op.subRow q15 q26 _))) _ (@Tropic.Lin.rzNeg q15 q32 _ (@Tropic.Lin.radd q15 q32 q30 _
       (@Tropic.spot_intro q15 q32 16 q30 15 rfl rfl) q29 _ (@Tropic.spot_intro q15 q32 14 q29 15 rfl rfl) _ _ (@Tropic.spot_intro q15 q32 17 _ 15 rfl rfl) (@Tropic.Op.subRow q15 _ q29))) :); have q131 := (Tropic.Lin.rzPlus _ _ _
       (@Tropic.Lin.radd q15 q32 _ _ (@Tropic.spot_intro q15 q32 13 _ 15 rfl rfl) q29 _ (@Tropic.spot_intro q15 q32 14 q29 15 rfl rfl) q27 _ (Tropic.spot_intro q15 q32 10 q27 15 rfl rfl) (@Tropic.Op.subRow q15 q27 q29)) _ q130 :);
       have q132 := (Tropic.spot_intro q15 q32 17 (Tropic.Step.zero q15) 15 rfl rfl :); have q134 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q27 _ q131) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17)))
       (Tropic.Lin.ofGood _ _ _ q27 _ _ _ q132 q133) :); let q141 := (hnatCast (α := ℝ) (HFinset.card (ink {q1})) :); have q148 := (Tropic.Op.subRow q66 q141 (hnatCast (α := ℝ) (HFinset.card {q1})) :); have q149 := (Tropic.spot_intro q66
       ({ base := 11, env := Tropic.fork q66 1 (Tropic.fork q66 0 (fun h => q67) fun h => q141) (Tropic.fork q66 2 (fun h => Tropic.Op.sub q66 q141 (hnatCast (α := ℝ) (HFinset.card {q1}))) (Tropic.fork q66 3 (fun h => hnatCast (α := ℝ)
       (HFinset.card {q1})) fun h => Tropic.Op.sub q66 (hnatCast (α := ℝ) (HFinset.card {q1})) q67)) }) 2 (Tropic.Op.sub q66 q141 (hnatCast (α := ℝ) (HFinset.card {q1}))) 11 rfl rfl :); have q150 := (Tropic.spot_intro q66
       ({ base := 11, env := Tropic.fork q66 1 (Tropic.fork q66 0 (fun h => q67) fun h => q141) (Tropic.fork q66 2 (fun h => Tropic.Op.sub q66 q141 (hnatCast (α := ℝ) (HFinset.card {q1}))) (Tropic.fork q66 3 (fun h => hnatCast (α := ℝ)
       (HFinset.card {q1})) fun h => Tropic.Op.sub q66 (hnatCast (α := ℝ) (HFinset.card {q1})) q67)) }) 3 (hnatCast (α := ℝ) (HFinset.card {q1})) 11 rfl rfl :); have q151 := (Tropic.spot_intro q66
       ({ base := 11, env := Tropic.fork q66 1 (Tropic.fork q66 0 (fun h => q67) fun h => q141) (Tropic.fork q66 2 (fun h => Tropic.Op.sub q66 q141 (hnatCast (α := ℝ) (HFinset.card {q1}))) (Tropic.fork q66 3 (fun h => hnatCast (α := ℝ)
       (HFinset.card {q1})) fun h => Tropic.Op.sub q66 (hnatCast (α := ℝ) (HFinset.card {q1})) q67)) }) 1 q141 11 rfl rfl :); have q152 := (Tropic.Lin.radd _ _ _ _ q149 _ _ q150 _ _ q151 q148 :); have q153 := (Tropic.Op.subRow q66 (hnatCast
       (α := ℝ) (HFinset.card {q1})) q67 :); have q154 := (Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q66 _ 4 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q66 _ 0 q67 11 rfl rfl) _ _ q150 q153 :); have q155 := (Tropic.Lin.ofZero _ _ true q141 _
       (Tropic.Lin.rzPlus _ _ _ q152 _ q154) :); have q156 := (Tropic.spot_intro q66 ({ base := 11, env := Tropic.fork q66 1 (Tropic.fork q66 0 (fun h => q67) fun h => q141) (Tropic.fork q66 2 (fun h => Tropic.Op.sub q66 q141 (hnatCast
       (α := ℝ) (HFinset.card {q1}))) (Tropic.fork q66 3 (fun h => hnatCast (α := ℝ) (HFinset.card {q1})) fun h => Tropic.Op.sub q66 (hnatCast (α := ℝ) (HFinset.card {q1})) q67)) }) 0 q67 11 rfl rfl :);
       have q158 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q66 q141 _) (@ink_card _)) :); have q159 := (Tropic.spot_intro q66
       ({ base := 11, env := Tropic.fork q66 1 (Tropic.fork q66 0 (fun h => q67) fun h => q141) (Tropic.fork q66 2 (fun h => Tropic.Op.sub q66 q141 (hnatCast (α := ℝ) (HFinset.card {q1}))) (Tropic.fork q66 3 (fun h => hnatCast (α := ℝ)
       (HFinset.card {q1})) fun h => Tropic.Op.sub q66 (hnatCast (α := ℝ) (HFinset.card {q1})) q67)) }) 4 (Tropic.Op.sub q66 (hnatCast (α := ℝ) (HFinset.card {q1})) q67) 11 rfl rfl :); have q160 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _
       (@Tropic.Op.eqSub q66 _ q67) (@reads_one q1)) :); have q161 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofGood _ _ _ q141 _ _ _ q149 q158) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 4))) (Tropic.Lin.ofGood _ _ _ q141 _ _ _ q159 q160) :); have q169 := (fun (q140 : ¬Scale.Mod (QS 500000000) q141) => have q164 := (fun (q162 : Tropic.Good q66 true true q141) =>
       have q163 := (Tropic.Step.sign_zero q66 q141 (trop_hnatCast (HFinset.card (ink {q1}))) q162 :); (Tropic.Step.cmp_z q66 q145 q141 q67 q140 q163 :) :); have q166 := (fun (q147 : ¬Tropic.Cmp q66 q79 q141 q67) =>
       have q157 := (Tropic.Lin.plus _ _ _ _ _ q155 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q156 q147) :); (Tropic.Lin.finish q66
       ({ base := 11, env := Tropic.fork q66 1 (Tropic.fork q66 0 (fun h => q67) fun h => q141) (Tropic.fork q66 2 (fun h => Tropic.Op.sub q66 q141 (hnatCast (α := ℝ) (HFinset.card {q1}))) (Tropic.fork q66 3 (fun h => hnatCast (α := ℝ)
       (HFinset.card {q1})) fun h => Tropic.Op.sub q66 (hnatCast (α := ℝ) (HFinset.card {q1})) q67)) }) true q141 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q66 _ 1 q141 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Lin.plus _ _ _ _ _ q157 _ q161) 0 (@Tropic.checked q66 _ _ 11 rfl rfl) q164 :) :); have q167 := (Tropic.Mag.weak _ _ _ _ _ _ q151 _ _ q156
       (Classical.byContradiction q166) (Tropic.Step.cmp_z q66 q145 q141 q67 q140) (Tropic.Mag.twoMark q66 q145) :); have q168 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q66 _ 0 q67 11 rfl rfl) _ _
       (@Tropic.spot_intro q66 _ 1 q141 11 rfl rfl) q140 q146 _ q167 (@Tropic.checked q66 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q168 :) :); have q170 := (@soot _ _ _ _ _ qi2 qi3 qi4 pos z _ _ q138 q139
       (Classical.byContradiction q169) :); have q172 := (fun (q137 : Tropic.Cmp q15 q21 q16 q29) => Iff.mp (@Iff.refl _) q170 (@Iff.mpr _ _ (@RTrop.grow G _ _ q25) q137) :); have q190 := (Tropic.Lin.ofGood _ _ true q27 false _ _
       (@Tropic.spot_intro q15 q32 15 _ 15 rfl rfl) (@Tropic.Op.maxX q15 _ _) :); have q194 := (@burn_nn G κ C (Tray.lab (tray z)) (Deck.X d q1 plus) warm :); have q195 := (@Iff.mp _ (Tropic.Good q15 true false q27)
       (@RTrop.le G 0 q11) q194 :); have q203 := (Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q15 q32 1 q16 15 rfl rfl) :); have q204 := (Tropic.Mag.ofUnit _ _ q28 _ (Tropic.Mag.negUnit _ _ _ q203) :); have q222 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q15 q32 _ _ q203) _ (@Tropic.Mag.marked q15 q32 _ q28 _ (@Tropic.spot_intro q15 q32 11 _ 15 rfl rfl) (@Tropic.Mag.leftMark q15 _ q28 q12 (@Tropic.Mag.rootMark q15 _))) :);
       have q227 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q32 1 q16 15 rfl rfl) _ _ q33 q19 q20 _ (@Tropic.Mag.weak q15 q32 _ _ _ _ q33 q16 _ (Tropic.spot_intro q15 q32 1 q16 15 rfl rfl) (@tall _ qi1)
       (Tropic.Step.cmp_z _ _ _ _ q19) (@Tropic.Mag.rightMark q15 _ q18 _ (@Tropic.Mag.rootMark q15 _))) q37 :); have q228 := (Tropic.spot_intro q15 q32 8 (Tropic.Step.cost q15 q18) 15 rfl rfl :);
       have q230 := (Tropic.Mag.marked _ _ _ _ _ q228 (Tropic.Mag.leftMark _ _ _ _ q229) :); have q232 := (Tropic.Mag.weak _ _ _ q42 _ _ (Tropic.spot_intro q15 q32 7 q18 15 rfl rfl) _ _ q228 (Tropic.Step.cost_lb q15 q18)
       (Tropic.Step.cmp_z _ _ _ _ q50) q231 :); have q233 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 q32 _ _ q203) _ (Tropic.Mag.plus _ _ _ _ q230 _ q232) :); have q236 := (fun (q226 : ¬Tropic.Cmp q15 (Scale.v G) q18 q16) =>
       have q234 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q32 1 q16 15 rfl rfl) _ _ (Tropic.spot_intro q15 q32 7 q18 15 rfl rfl) q226 q20 _ q233 q54 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q227 q234) :) :);
       have q237 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q18) (Classical.byContradiction q236) :); have q238 := (@Iff.mp _ (¬Tropic.Cmp q15 (Scale.v G) q16 q31) (@Iff.refl _) q237 :); have q240 := (Tropic.Mag.strong _ _
       (Scale.v G) _ _ _ (Tropic.spot_intro q15 q32 1 q16 15 rfl rfl) _ _ (Tropic.spot_intro q15 q32 7 q18 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q20 :); have q243 := (fun
       (q225 : Tropic.Promo q15 true q18 q31) => have q239 := (Tropic.Step.cmp_link _ q42 _ _ (Tropic.Step.promo_cmp _ _ _ _ q225) (Tropic.Step.cmp_z _ _ _ _ q50) :); have q241 := (Tropic.Mag.weak _ _ _ q42 _ _
       (Tropic.spot_intro q15 q32 7 q18 15 rfl rfl) _ _ (Tropic.spot_intro q15 q32 18 q31 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q225) (Tropic.Step.cmp_z _ _ _ _ q50) (Tropic.Mag.twoMark q15 (Scale.v G)) :);
       have q242 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q32 18 q31 15 rfl rfl) _ _ (Tropic.spot_intro q15 q32 1 q16 15 rfl rfl) q238 q239 _ (Tropic.Mag.plus _ _ _ _ q240 _ q241) (@Tropic.checked q15 q32 _ 15 rfl rfl) :);
       (Tropic.Mag.finish _ _ q242 :) :); have q244 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q15 q32 18 q31 15 rfl rfl) q243 :); have q248 := (fun (q223 : ¬Tropic.Promo q15 true q18 q28) =>
       have q224 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q15 q32 12 q28 15 rfl rfl) q223 :); have q245 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) q224 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 15 18))) q244 :); have q246 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q15 q32 _ q18 _ (@Tropic.Lin.radd q15 q32 q31 _ (@Tropic.spot_intro q15 q32 18 q31 15 rfl rfl) q28 _
       (Tropic.spot_intro q15 q32 12 q28 15 rfl rfl) q18 _ (Tropic.spot_intro q15 q32 7 q18 15 rfl rfl) (@Tropic.Op.subRow q15 q18 q28))) _ q245 :); (Tropic.Lin.finish q15 q32 true q18 true (Tropic.Pack.spot (Nat.pow 15 7))
       (Tropic.spot_intro q15 q32 7 q18 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 18)) (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 18))))) q246 0 (@Tropic.checked q15 q32 _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q15 _ q18) (@And.left _ _
       (@Q_large _))) :) :); have q249 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q248) :); have q250 := (Tropic.Step.cmp_link _ q42 _ _ q249 (Tropic.Step.cmp_z _ _ _ _ q50) :); have q251 := (Tropic.Mag.weak _ _ _ q42 _ _
       (Tropic.spot_intro q15 q32 12 q28 15 rfl rfl) _ _ (@Tropic.spot_intro q15 q32 11 _ 15 rfl rfl) (Tropic.Step.cost_lb q15 q28) q250 q214 :); have q252 := (Tropic.Mag.plus _ _ _ _ q251 _ (@Tropic.Mag.weak q15 q32 _ q42 q18 _
       (Tropic.spot_intro q15 q32 7 q18 15 rfl rfl) q28 _ (Tropic.spot_intro q15 q32 12 q28 15 rfl rfl) q249 (Tropic.Step.cmp_z _ _ _ _ q50) q214) :); have q253 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q15 q32 1 q16 15 rfl rfl) _ _ (Tropic.spot_intro q15 q32 7 q18 15 rfl rfl) q50 q20 _ (Tropic.Mag.plus _ _ _ _ q222 _ q252) (@Tropic.checked q15 q32 _ 15 rfl rfl) :); have q264 := (fun (q2 : ¬Much
       (wGoal G) q11 1) => have q181 := (fun (q180 : ¬Grow (wGoal G) 1 q11) => q2 (@Iff.mpr _ _ (@Iff.refl _) q180) :); have q182 := (@Iff.mp _ (Tropic.Cmp q15 q21 q16 q27) (@RTrop.grow G (wGoal G) 1 q11)
       (Classical.byContradiction q181) :); have q185 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q32 1 q16 15 rfl rfl) _ _ (Tropic.spot_intro q15 q32 10 q27 15 rfl rfl) q182 q20 (Tropic.Mag.rootMark q15 q21) :);
       have q188 := (fun (q136 : Tropic.Promo q15 false q27 q30) => have q179 := (fun (q173 : ¬Tropic.Cmp q15 q42 q30 q29) => have q175 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q15 q32 14 q29 15 rfl rfl) q173 :);
       have q176 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 17)) (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q132 q174) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14))) q175 :); have q177 := (Tropic.Lin.plus _ _ _ _ _
       (@Tropic.Lin.ofZero q15 q32 _ q30 _ (@Tropic.Lin.radd q15 q32 q30 _ (Tropic.spot_intro q15 q32 16 q30 15 rfl rfl) q29 _ (Tropic.spot_intro q15 q32 14 q29 15 rfl rfl) _ _ q132 (@Tropic.Op.subRow q15 _ q29))) _ q176 :);
       (Tropic.Lin.finish q15 q32 true q30 false (Tropic.Pack.spot (Nat.pow 15 16)) (Tropic.spot_intro q15 q32 16 q30 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 16)) (Tropic.Pack.spot
       (Nat.pow 15 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14))))) q177 0 (@Tropic.checked q15 q32 _ 15 rfl rfl)
       (Tropic.Step.promo_sign _ _ _ _ q136) :) :); have q183 := (Tropic.Step.cmp_link _ q42 _ _ (Tropic.Step.promo_cmp _ _ _ _ q136) (Tropic.Step.cmp_link _ _ _ _ q182 q20) :); have q184 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q179) q183 :); have q186 := (Tropic.Mag.plus _ _ _ _ q185 _ (@Tropic.Mag.plus q15 q32 q21 _ (@Tropic.Mag.weak q15 q32 q21 q42 q27 _ (Tropic.spot_intro q15 q32 10 q27 15 rfl rfl) q30 _
       (Tropic.spot_intro q15 q32 16 q30 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q136) (Tropic.Step.cmp_link _ _ _ _ q182 q20) (@Tropic.Mag.twoMark q15 q21)) _ (@Tropic.Mag.weak q15 q32 q21 q42 q30 _
       (Tropic.spot_intro q15 q32 16 q30 15 rfl rfl) q29 _ (Tropic.spot_intro q15 q32 14 q29 15 rfl rfl) (Classical.byContradiction q179) q183 (@Tropic.Mag.twoMark q15 q21))) :); have q187 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q15 q32 14 q29 15 rfl rfl) _ _ (Tropic.spot_intro q15 q32 1 q16 15 rfl rfl) q172 q184 _ q186 (@Tropic.checked q15 q32 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q187 :) :);
       have q189 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q15 q32 16 q30 15 rfl rfl) q188 :); have q191 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 15)) q190 (Tropic.Pack.spot (Nat.pow 15 16)) q189 :);
       have q197 := (fun (q193 : Tropic.Good q15 true true q27) => Tropic.Step.cmp_link _ _ _ _ q182 q20 (Tropic.Step.sign_zero _ _ q195 q193) :); have q199 := (fun (q129 : ¬Tropic.Promo q15 true q27 q26) =>
       have q135 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q15 q32 9 q26 15 rfl rfl) q129 :); have q192 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) q135 _ q191 :);
       (Tropic.Lin.finish q15 q32 true q27 true (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.spot_intro q15 q32 10 q27 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 15)) (Tropic.Pack.spot
       (Nat.pow 15 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 16)) (Tropic.Pack.spot (Nat.pow 15 14))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 17))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 15)) (Tropic.Pack.spot
       (Nat.pow 15 16))))) (Tropic.Lin.plus _ _ _ _ _ q134 _ q192) 0 (@Tropic.checked q15 q32 _ 15 rfl rfl) q197 :) :); have q200 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q199) :);
       have q201 := (Tropic.Step.cmp_link _ q42 _ _ q200 (Tropic.Step.cmp_link _ _ _ _ q182 q20) :); have q211 := (Tropic.Mag.weak _ _ _ q42 _ _ (Tropic.spot_intro q15 q32 10 q27 15 rfl rfl) _ _
       (Tropic.spot_intro q15 q32 9 q26 15 rfl rfl) q200 (Tropic.Step.cmp_link _ _ _ _ q182 q20) (Tropic.Mag.twoMark q15 q28) :); have q213 := (fun (q202 : Tropic.Cmp q15 q42 q23 q16) => have q208 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q15 q32 2 q23 15 rfl rfl) _ _ (Tropic.spot_intro q15 q32 1 q16 15 rfl rfl) q202 q207 (Tropic.Mag.twoMark q15 q28) :); have q209 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q15 q32 2 q23 15 rfl rfl) _
       (Tropic.Mag.plus _ _ _ _ q204 _ q208) (@Tropic.checked q15 q32 _ 15 rfl rfl) :); have q210 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q32 1 q16 15 rfl rfl) _ _
       (Tropic.spot_intro q15 q32 10 q27 15 rfl rfl) q182 q20 q209 :); have q212 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q32 9 q26 15 rfl rfl) _ _ (Tropic.spot_intro q15 q32 1 q16 15 rfl rfl) q128 q201 _
       (Tropic.Mag.plus _ _ _ _ q210 _ q211) (@Tropic.checked q15 q32 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q212 :) :); have q215 := (Tropic.Mag.weak _ _ _ q42 _ _ (Tropic.spot_intro q15 q32 2 q23 15 rfl rfl) _ _
       (Tropic.spot_intro q15 q32 3 q21 15 rfl rfl) (Tropic.Step.cost_ub _ _ q213) q207 q214 :); have q216 := (Tropic.Mag.plus _ _ _ _ q215 _ (@Tropic.Mag.marked q15 q32 _ q12 _ q43 (@Tropic.Mag.rightMark q15 _ q28 q12
       (@Tropic.Mag.rootMark q15 _))) :); have q255 := (fun (q62 : Tropic.Cmp q15 q42 q21 q12) => have q217 := (Tropic.Mag.plus _ _ _ _ q216 _ (@Tropic.Mag.plus q15 q32 _ _ (@Tropic.Mag.weak q15 q32 _ q42 q12 _
       (Tropic.spot_intro q15 q32 5 q12 15 rfl rfl) _ _ q43 (Tropic.Step.cost_lb q15 q12) q41 q214) _ (@Tropic.Mag.weak q15 q32 _ q42 q21 _ (Tropic.spot_intro q15 q32 3 q21 15 rfl rfl) q12 _ (Tropic.spot_intro q15 q32 5 q12 15 rfl rfl) q62
       (@Tropic.Step.cmp_link q15 q42 q23 q21 (Tropic.Step.cost_ub _ _ q213) q207) q214)) :); have q218 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q15 q32 2 q23 15 rfl rfl) _ q217 (@Tropic.checked q15 q32 _ 15 rfl rfl) :);
       have q219 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q32 1 q16 15 rfl rfl) _ _ (Tropic.spot_intro q15 q32 10 q27 15 rfl rfl) q182 q20 q218 :); have q220 := (Tropic.Mag.plus _ _ _ _ q219 _
       (@Tropic.Mag.weak q15 q32 _ q42 q27 _ (Tropic.spot_intro q15 q32 10 q27 15 rfl rfl) q26 _ (Tropic.spot_intro q15 q32 9 q26 15 rfl rfl) q200 (Tropic.Step.cmp_link _ _ _ _ q182 q20) q214) :);
       have q221 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q32 9 q26 15 rfl rfl) _ _ (Tropic.spot_intro q15 q32 1 q16 15 rfl rfl) q128 q201 _ q220 (@Tropic.checked q15 q32 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _
       (Tropic.Mag.joinOut _ _ _ _ q221 q253) :) :); have q256 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q15 q32 5 q12 15 rfl rfl) q255 :); have q259 := (Tropic.Step.cmp_link _ q42 _ _
       (Tropic.Step.cost_ub _ _ q213) q207 :); have q261 := (fun (q60 : ¬Tropic.Cmp q15 q42 q21 q22) => have q257 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q15 q32 0 q22 15 rfl rfl) q60 :);
       have q258 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q256 (Tropic.Pack.spot (Nat.pow 15 0)) q257 :); (Tropic.Lin.finish q15 q32 false q21 true (Tropic.Pack.spot (Nat.pow 15 3))
       (Tropic.spot_intro q15 q32 3 q21 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Lin.plus _ _ _ _ _ q61 _ q258) 0 (@Tropic.checked q15 q32 _ 15 rfl rfl) q259 :) :);
       have q262 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q261) q259 :); have q263 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) q59 q262 _
       (@Tropic.Mag.plus q15 q32 _ _ (@Tropic.Mag.plus q15 q32 _ _ (@Tropic.Mag.ofUnit q15 q32 _ _ (Tropic.Mag.negUnit _ _ _ q203)) _ (@Tropic.Mag.scaleLB q15 q32 _ q21 _ (Tropic.spot_intro q15 q32 2 q23 15 rfl rfl))) _
       (@Tropic.Mag.plus q15 q32 _ _ (@Tropic.Mag.weak q15 q32 _ q42 q23 _ (Tropic.spot_intro q15 q32 2 q23 15 rfl rfl) q21 _ (Tropic.spot_intro q15 q32 3 q21 15 rfl rfl) (Tropic.Step.cost_ub _ _ q213) q207 (Tropic.Mag.twoMark q15
       (Scale.v G))) _ (@Tropic.Mag.weak q15 q32 _ q42 q21 _ (Tropic.spot_intro q15 q32 3 q21 15 rfl rfl) q22 _ (Tropic.spot_intro q15 q32 0 q22 15 rfl rfl) (Classical.byContradiction q261) q259 (Tropic.Mag.twoMark q15 (Scale.v G)))))
       (@Tropic.checked q15 q32 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q263 :) :); (Classical.byContradiction q264 :)
     exact q265)
