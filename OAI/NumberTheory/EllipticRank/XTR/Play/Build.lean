-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Deck
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Room

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
namespace Deck

/-- Initializing just the base. -/
theorem seed (F : Bay E (peak G))
    (b : Reads → Bit → E.Ray) (l : Legal b)
    (box : ∀ r s, (b r s).ZBox rawRad)
    (wave : ∀ r s, F.Wave (b r s) (b r (rev s))) :
    ∃ d : Deck E, d.base = b ∧ d.Box rawRad := by
  refine ⟨⟨F,fun t => b (ifst (isnd (ifst t))) (isnd t), by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (l J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ =>
                                                              ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                                              (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Reads) Row) J) (Transfer.Prog.plot_read
                                                              ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2)
                                                              (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                              (GermKit.U.standard Type) Transfer.Prog.empty Bit) (Reads ×ᵢ Row)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2)
                                                              (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                                              (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Bit ×ᵢ Reads ×ᵢ Row)) Bit) J) ‹Plot x›)))))))
                                                              (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
                                                              ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                              (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Name) Bit) J) ‹Plot x›)),?wave⟩,?_,fun _ => box _ _⟩
  · intros; simp; apply wave
  · funext r s; simp [base,readName]

theorem Box.atom {d : Deck E} (x : d.Box rawRad) (b q s i) :
    (d.atom b q s i).ZBox atomRad := by
  unfold Deck.atom a
  set X := d.x _ _
  have xb : X.ZBox rawRad := x _
  intro w
  refine ⟨xb.integral.bend (dial_whole _ _) w,?_⟩
  rw [Ray.bend_val]
  (suffices qqq0 : ∀ (x15 : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x15) → (Scale.Mod G y) → (@And (@Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor x15)) x15) (hintCast
     (-rawRad) ≤ x15 ∧ x15 ≤ hintCast rawRad)) → hintCast (-atomRad) ≤ (dial G (ieval q i) s).run x15 ∧ (dial G (ieval q i) s).run x15 ≤ hintCast atomRad from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qqi1
      have qq1 := @Obj.Stage.Eval.x G κ C (E.V w) (X.val w) (X.val w) (Obj.stageOf (X.val w) (X.val w))
      have qq2 := Obj.Stage.Eval.rescore qq1 _ (@Curve.mono G (dial G (ieval q i) s)) (@Curve.mod G (dial G (ieval q i) s)) (@Curve.legal G (dial G (ieval q i) s))
      have qq3 := Obj.Stage.Eval.within_iff qq2 (hintCast (-atomRad)) (hintCast atomRad)
      have qq4 := Obj.Stage.usingHyp _ (Obj.Stage.Two.goal qq3) (@Obj.Stage.Two.hyp G κ C _ _ _ _ _ _ (@stage_ZOn G κ C _ _ _ _ _ _ qq1 _ _)) (xb w)
      exact Obj.Stage.finish _ qq4 qqq0))
  simp only [hintCast_neg]
  rintro y _ _ _ ⟨_,a,b⟩
  exact abs_le.mp (effect_raw _ _ (abs_le.mpr ⟨a,b⟩))

def Ready (d : Deck E) :=
  ∃ d' : Deck E, d'.base = d.base ∧ d'.Box pathRad ∧ d'.Plays

set_option maxHeartbeats 4000000 in
/-- Complete deck from running sums (they form waves via Fold). -/
theorem ready {d : Deck E} (x : d.Box rawRad)
    (P : Bit → Page → Bit → ℕˢ → E.Ray) (l : Legal P)
    (box : ∀ b q s i, (P b q s i).ZBox pathRad)
    (zero : ∀ b q s, P b q s 0 = 0)
    (step : ∀ b q s i, P b q s (hval i+1) = P b q s (hval i) + d.atom b q s i) :
    Ready d := by
  have whole (b q s i) : (P b q s i).Whole (peak G) :=
    (box _ _ _ _).whole (by (set_option backward.isDefEq.respectTransparency false in
                             have qq2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let qq3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 }
                             have qq4 := Tropic.X.Map.weak qq3 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal 0 pathRad
                             have qq5 := Tropic.Op.subRow qq3 (hintCast 0) (hintCast (hnatCast (QN 507300000)))
                             let qq6 := Tropic.Step.zero qq3
                             have qq7 := Tropic.Op.aliasEq qq3 (hintCast 0) qq6 Cash.NSARules.int_zero
                             have qq8 := @Cash.Proof.mzr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup qq3) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup qq3) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                               (Tropic.X.NF.setup qq3)))
                             have qq9 := Tropic.X.NF.scale qq3 qq6 (hintCast 0) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup qq3)) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup qq3)) 0 1 0 0 rfl qq7 rfl qq8
                             have qq10 := Tropic.Op.aliasEq qq3 (hintCast (hnatCast (QN 507300000))) (hnatCast (QN 507300000)) (Cash.NSARules.int_nat (QN 507300000))
                             have qq11 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup qq3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup qq3) (hnatCast (QN 507300000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El
                               (fixed ℝ)) (Tropic.X.NF.setup qq3)))
                             have qq12 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq3) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq11 (@Eq.refl Bool true)
                             have qq13 := Tropic.X.NF.scale qq3 (hnatCast (QN 507300000)) (hintCast (hnatCast (QN 507300000))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup qq3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El
                               (fixed ℝ)) (Tropic.X.NF.setup qq3) (hnatCast (QN 507300000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup qq3)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup qq3)
                               (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup qq3) (hnatCast (QN 507300000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup qq3)))) 0 1 0 0
                               (@Eq.refl Bool true) qq10 (Tropic.X.NF.atom qq3 (hnatCast (QN 507300000))) qq12
                             have qq14 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup qq3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup qq3) (hnatCast (QN 507300000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El
                               (fixed ℝ)) (Tropic.X.NF.setup qq3))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have qq15 := Tropic.X.D.good qq3 true (Tropic.Op.sub qq3 (hintCast 0) (hintCast (hnatCast (QN 507300000)))) false (hnatCast (QN 507300000)) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup qq3)
                               (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup qq3) (hnatCast (QN 507300000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup qq3)))) (Tropic.X.NF.atom qq3
                               (hnatCast (QN 507300000))) (Cash.NSARules.nat_nonneg (QN 507300000))
                             have qq16 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup qq3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup qq3) (hnatCast (QN 507300000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El
                               (fixed ℝ)) (Tropic.X.NF.setup qq3))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have qq17 := Tropic.X.D.doneNeg _ _ _ _ _ qq15 (Tropic.X.NF.sub _ _ _ _ _ _ _ qq5 qq9 qq13 qq14) qq16
                             have qq18 := @Iff.mpr _ (Tropic.Good qq3 true true (Tropic.Op.sub qq3 (hintCast 0) (hintCast (hnatCast (QN 507300000))))) qq4 qq17
                             exact Classical.byContradiction (fun (qq1 : ¬0 ≤ pathRad) => qq1 qq18))) (by 
                                             (set_option backward.isDefEq.respectTransparency false in
                                              rename_i qqi1
                                              have qq2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let qq3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq2 }
                                              let qq4 := QN 507300000
                                              let qq5 : (Hy ℝ) := hnatCast qq4
                                              let qq6 : (Hy ℝ) := hintCast (hnatCast qq4)
                                              let qq7 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq3) qq5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq3))
                                              let qq8 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq3) (⟨1, 0, 0⟩) qq7
                                              have qq9 := Tropic.X.D.good qq3 true qq6 false qq5 qq8 (Tropic.X.NF.atom qq3 qq5) (Cash.NSARules.nat_nonneg qq4)
                                              have qq10 := Tropic.Op.aliasEq qq3 qq6 qq5 (Cash.NSARules.int_nat qq4)
                                              have qq11 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq3) qq7
                                              have qq12 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq3) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq11 (@Eq.refl Bool true)
                                              have qq13 := Tropic.X.NF.scale qq3 qq5 qq6 qq8 qq8 0 1 0 0 (@Eq.refl Bool true) qq10 (Tropic.X.NF.atom qq3 qq5) qq12
                                              let qq14 := Q 507300000
                                              let qq16 := Tropic.Step.two qq3
                                              have qq17 := @Nat.le_of_ble_eq_true (Nat.succ 507300000) 509000000 rfl
                                              let qq18 := Q 509000000
                                              let qq19 := Tropic.Step.one qq3
                                              have qq20 := @Iff.mp _ (¬Tropic.Cmp qq3 qq14 qq18 qq19) (@Iff.refl _) (Q_gap qq17)
                                              let qq21 := Scale.v (QS 509000000)
                                              have qq22 := Tropic.Step.cmp_link qq3 qq21 qq18 qq19 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ qq20)
                                              let qq23 := Tropic.Step.cost qq3 qq21
                                              let qq24 := Scale.R.val (Scale.res G (Scale.v polish))
                                              let qq25 := Scale.v polish - qq24
                                              let qq26 : (Tropic.Basis qq3) := { base := 11, env := Tropic.fork qq3 5 (Tropic.fork qq3 2 (Tropic.fork qq3 0 (fun h => qq23) (Tropic.fork qq3 1 (fun h => Tropic.Step.cost qq3 qq24) fun h =>
                                                                                   qq24)) (Tropic.fork qq3 3 (fun h => qq21) (Tropic.fork qq3 4 (fun h => qq19) fun h => qq14))) (Tropic.fork qq3 8 (Tropic.fork qq3 6 (fun h =>
                                                Tropic.Step.cost qq3 qq14) (Tropic.fork qq3 7 (fun h => qq18) fun h => qq6)) (Tropic.fork qq3 9 (fun h => qq5) (Tropic.fork qq3 10 (fun h => Q 510000000) fun h => qq25))) }
                                              have qq27 := Tropic.spot_intro qq3 qq26 6 (Tropic.Step.cost qq3 qq14) 11 rfl rfl
                                              let qq28 := Tropic.Mag.join qq3 (Tropic.Mag.join qq3 qq16 qq14) qq24
                                              have qq29 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark qq3 qq28)
                                              have qq30 := Tropic.Mag.marked _ _ _ _ _ qq27 (Tropic.Mag.rightMark _ _ _ _ qq29)
                                              have qq33 := fun (qq31 : Tropic.Good qq3 false false qq14) => @Iff.mp (0 < qq14) (¬Tropic.Good qq3 true true qq14) (Tropic.Op.ltNot qq3 (Tropic.Step.zero qq3) qq14) (@And.left _ _ (@Q_large _))
                                                (Tropic.Step.of_zero qq3 qq14 true qq31)
                                              have qq34 := Tropic.Mag.weak _ _ _ qq16 _ _ (Tropic.spot_intro qq3 qq26 5 qq14 11 rfl rfl) _ _ qq27 (Tropic.Step.cost_lb qq3 qq14) qq33 (Tropic.Mag.leftMark _ _ _ _ qq29)
                                              have qq35 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq3 _ _ _ (@Tropic.Mag.ofOne qq3 _ _ (@Tropic.spot_intro qq3 _ 4 qq19 11 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ qq30 _ qq34)
                                              have qq36 := @Iff.mp _ (¬Tropic.Cmp qq3 qq16 qq14 qq19) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                              have qq37 := Tropic.checked qq3 qq26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 11 5))))))) 11 rfl rfl
                                              have qq38 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq3 qq26 4 qq19 11 rfl rfl) _ _ (Tropic.spot_intro qq3 qq26 5 qq14 11 rfl rfl) qq36 qq22 _ qq35 qq37
                                              have qq39 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq3 qq26 1 _ 11 rfl rfl) (@Tropic.Mag.rightMark qq3 qq28 _ qq24 (Tropic.Mag.rootMark qq3 qq28))
                                              have qq42 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq3 qq26 _ qq14 _ qq27 (@Tropic.Mag.rightMark qq3 _ qq16 qq14 (@Tropic.Mag.rootMark qq3 _))) _ (@Tropic.Mag.weak qq3 qq26 _ qq16 qq14 _
                                                (Tropic.spot_intro qq3 qq26 5 qq14 11 rfl rfl) _ _ qq27 (Tropic.Step.cost_lb qq3 qq14) qq33 (@Tropic.Mag.leftMark qq3 _ qq16 qq14 (@Tropic.Mag.rootMark qq3 _)))
                                              have qq43 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq3 qq26 _ _ (@Tropic.Mag.ofOne qq3 qq26 _ (Tropic.spot_intro qq3 qq26 4 qq19 11 rfl rfl))) _ qq42
                                              have qq44 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq3 qq26 4 qq19 11 rfl rfl) _ _ (Tropic.spot_intro qq3 qq26 5 qq14 11 rfl rfl) qq36 qq22 _ qq43 qq37
                                              have qq47 := fun (qq45 : Tropic.Good qq3 false false qq23) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq45)
                                              have qq54 := fun (qq41 : Tropic.Cmp qq3 qq16 qq23 qq19) => have qq48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq3 qq26 0 qq23 11 rfl rfl) _ _
                                                (Tropic.spot_intro qq3 qq26 4 qq19 11 rfl rfl) qq41 qq47 (@Tropic.Mag.leftMark qq3 _ qq16 qq14 (@Tropic.Mag.rootMark qq3 _)) :); have qq49 := (Tropic.Mag.plus _ _ _ _
                                                (@Tropic.Mag.ofUnit qq3 qq26 _ _ (@Tropic.Mag.negUnit qq3 qq26 _ (@Tropic.Mag.ofOne qq3 qq26 _ (Tropic.spot_intro qq3 qq26 4 qq19 11 rfl rfl)))) _ qq48 :);
                                                have qq50 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq3 qq26 0 qq23 11 rfl rfl) _ qq49 (@Tropic.checked qq3 qq26 _ 11 rfl (@Eq.refl Bool true)) :);
                                                have qq51 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq3 qq26 7 qq18 11 rfl rfl) _ _ (Tropic.spot_intro qq3 qq26 4 qq19 11 rfl rfl) (@And.right _ _ (@QS_cmp _))
                                                (Tropic.Step.cmp_z _ _ _ _ qq20) qq50 :); have qq52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq3 qq26 4 qq19 11 rfl rfl) _ _
                                                (Tropic.spot_intro qq3 qq26 7 qq18 11 rfl rfl) qq20 qq22 _ qq51 (@Tropic.checked qq3 qq26 _ 11 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq44 qq52) :)
                                              have qq56 := Tropic.spot_intro qq3 qq26 10 (Q 510000000) 11 rfl rfl
                                              have qq57 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
                                              have qq58 := @Iff.mp _ (¬Tropic.Cmp qq3 qq18 (Q 510000000) qq19) (@Iff.refl _) (Q_gap qq57)
                                              have qq59 := Tropic.Mag.weak _ _ _ _ _ _ qq56 _ _ (Tropic.spot_intro qq3 qq26 4 qq19 11 rfl rfl) (@tall _ qqi1) (Tropic.Step.cmp_z _ _ _ _ qq58) (@Tropic.Mag.rightMark qq3 _ qq16 _
                                                (@Tropic.Mag.rootMark qq3 _))
                                              have qq60 := @Iff.mp _ (¬Tropic.Cmp qq3 qq16 (Q 510000000) qq19) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                              have qq61 := Tropic.checked qq3 qq26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))))) 11 rfl rfl
                                              have qq62 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq3 qq26 4 qq19 11 rfl rfl) _ _ qq56 qq60 qq22 _ qq59 qq61
                                              have qq64 := Tropic.Mag.rootMark qq3 (Tropic.Mag.join qq3 (Tropic.Mag.join qq3 qq16 qq18) (Scale.v G))
                                              have qq65 := Tropic.Mag.weak _ _ _ _ _ _ qq56 _ _ (Tropic.spot_intro qq3 qq26 4 qq19 11 rfl rfl) (@tall _ qqi1) (Tropic.Step.cmp_z _ _ _ _ qq58) (Tropic.Mag.rightMark _ _ _ _ qq64)
                                              have qq66 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq3 qq26 4 qq19 11 rfl rfl) _ _ qq56 qq60 qq22 _ qq65 qq61
                                              have qq67 := Tropic.Mag.joinOut _ _ _ _ qq66 (@Tropic.Mag.forceOut qq3 qq26 _ qq18 qq19 _ (Tropic.spot_intro qq3 qq26 4 qq19 11 rfl rfl) _ _ qq56 qq58 qq22 _ qq65 qq61)
                                              have qq70 := fun (qq63 : ¬Tropic.Cmp qq3 (Scale.v G) qq21 qq19) => have qq68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq3 qq26 4 qq19 11 rfl rfl) _ _
                                                (Tropic.spot_intro qq3 qq26 3 qq21 11 rfl rfl) qq63 qq22 _ (@Tropic.Mag.weak qq3 qq26 _ qq18 qq21 _ (Tropic.spot_intro qq3 qq26 3 qq21 11 rfl rfl) qq19 _
                                                (Tropic.spot_intro qq3 qq26 4 qq19 11 rfl rfl) (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_link qq3 qq16 qq23 qq21 (Tropic.Step.cost_ub _ _ qq54) qq47) (@Tropic.Mag.rightMark qq3 _ qq16 qq18
                                                (@Tropic.Mag.leftMark qq3 _ _ _ qq64))) (@Tropic.checked qq3 qq26 _ 11 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq67 qq68) :)
                                              have qq71 := Tropic.Op.impApp _ _ (@Scale.res_approx G (Scale.v polish)) (Classical.byContradiction qq70)
                                              have qq72 := @Iff.mp _ (¬Tropic.Cmp qq3 (Scale.v G) qq19 qq25) (@Iff.refl _) qq71
                                              have qq73 := Tropic.Step.cmp_link _ qq16 _ _ (Tropic.Step.cost_ub _ _ qq54) qq47
                                              have qq74 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq3 qq26 4 qq19 11 rfl rfl)
                                              let qq75 := Tropic.Mag.join qq3 qq16 (Scale.v G)
                                              have qq76 := Tropic.Mag.ofUnit _ _ qq75 _ (Tropic.Mag.negUnit _ _ _ qq74)
                                              have qq77 := Tropic.Mag.scaleLB qq3 qq26 qq75 qq21 (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.spot_intro qq3 qq26 0 qq23 11 rfl rfl)
                                              have qq78 := Tropic.Mag.leftMark qq3 qq75 qq16 (Scale.v G) (Tropic.Mag.rootMark qq3 qq75)
                                              have qq79 := Tropic.Mag.weak qq3 qq26 qq75 qq16 qq23 (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.spot_intro qq3 qq26 0 qq23 11 rfl rfl) qq21 (Tropic.Pack.spot (Nat.pow 11 3))
                                                (Tropic.spot_intro qq3 qq26 3 qq21 11 rfl rfl) (Tropic.Step.cost_ub _ _ qq54) qq47 qq78
                                              have qq85 := fun (qq55 : Tropic.Cmp qq3 qq16 qq21 qq25) => have qq80 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq3 qq26 3 qq21 11 rfl rfl) _ _
                                                (Tropic.spot_intro qq3 qq26 11 qq25 11 rfl rfl) qq55 qq73 qq78 :); have qq81 := (Tropic.Mag.plus qq3 qq26 qq75 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 11 0)))) qq79 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) qq80 :);
                                                have qq82 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq76 _ qq77) _ qq81 :); have qq83 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq3 qq26 11 qq25 11 rfl rfl) _ _
                                                (Tropic.spot_intro qq3 qq26 4 qq19 11 rfl rfl) qq72 (Tropic.Step.cmp_link _ _ _ _ qq55 qq73) _ qq82 (@Tropic.checked qq3 qq26 _ 11 rfl (@Eq.refl Bool true)) :);
                                                (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq62 qq83) :)
                                              let qq86 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq3) qq24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq3))
                                              have qq87 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq3) qq86 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              let qq88 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq3) qq21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq3)))
                                              have qq89 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq3) qq88
                                              have qq90 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq3) _ _ _ _ _ qq87 qq89
                                              have qq91 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq3 qq21 qq24) (Tropic.X.NF.atom qq3 qq21) (Tropic.X.NF.atom qq3 qq24) qq90
                                              let qq92 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq3) (⟨0, 1, 0⟩) qq86
                                              have qq93 := Tropic.X.D.small qq3 false qq21 false qq25 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq3) qq88 qq92) qq91 qq85
                                              let qq94 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq3) (⟨1, 0, 0⟩) qq86
                                              have qq96 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq3) qq86 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have qq97 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup qq3) qq88 qq92 qq94 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq3)) qq88 qq96 qq89
                                              have qq100 := fun (qq40 : ¬Tropic.Cmp qq3 qq16 qq21 qq24) => have qq95 := (Tropic.X.D.small qq3 false qq21 false qq24 qq94 (Tropic.X.NF.atom qq3 qq24) qq40 :);
                                                have qq98 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ qq95 qq93 qq97) (Tropic.X.NF.atom qq3 qq21) :);
                                                (Tropic.Step.cmp_link _ qq16 _ _ (Tropic.Step.cost_ub _ _ qq54) qq47 qq98 :)
                                              have qq101 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq100) qq73
                                              have qq102 := Tropic.spot_intro qq3 qq26 1 (Tropic.Step.cost qq3 qq24) 11 rfl rfl
                                              have qq103 := Tropic.Mag.weak _ _ _ qq16 _ _ (Tropic.spot_intro qq3 qq26 2 qq24 11 rfl rfl) _ _ qq102 (Tropic.Step.cost_lb qq3 qq24) qq101 (Tropic.Mag.leftMark _ _ _ _ qq29)
                                              have qq104 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq39 _ qq103) _ (@Tropic.Mag.plus qq3 qq26 qq28 _ (@Tropic.Mag.weak qq3 qq26 qq28 qq16 qq23 _
                                                (Tropic.spot_intro qq3 qq26 0 qq23 11 rfl rfl) qq21 _ (Tropic.spot_intro qq3 qq26 3 qq21 11 rfl rfl) (Tropic.Step.cost_ub _ _ qq54) qq47 (Tropic.Mag.leftMark _ _ _ _ qq29)) _
                                                (@Tropic.Mag.weak qq3 qq26 qq28 qq16 qq21 _ (Tropic.spot_intro qq3 qq26 3 qq21 11 rfl rfl) qq24 _ (Tropic.spot_intro qq3 qq26 2 qq24 11 rfl rfl) (Classical.byContradiction qq100) qq73
                                                (Tropic.Mag.leftMark _ _ _ _ qq29)))
                                              have qq105 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq3 qq26 0 qq23 11 rfl rfl) _ qq104 (@Tropic.checked qq3 qq26 _ 11 rfl (@Eq.refl Bool true))
                                              have qq106 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq3 qq26 7 qq18 11 rfl rfl) _ _ (Tropic.spot_intro qq3 qq26 4 qq19 11 rfl rfl) (@And.right _ _ (@QS_cmp _))
                                                (Tropic.Step.cmp_z _ _ _ _ qq20) qq105
                                              have qq107 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq3 qq26 4 qq19 11 rfl rfl) _ _ (Tropic.spot_intro qq3 qq26 7 qq18 11 rfl rfl) qq20 qq22 _ qq106
                                                (@Tropic.checked qq3 qq26 _ 11 rfl (@Eq.refl Bool true))
                                              have qq108 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq28 _ qq74) _ qq30
                                              have qq115 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq3) qq7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have qq117 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq3) qq7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              let qq118 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq3) (⟨0, 1, 0⟩) qq7
                                              let qq127 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq3) qq14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq3))
                                              let qq128 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq3) (⟨1, 0, 0⟩) qq127
                                              have qq130 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq3) qq127 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have qq131 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq3) qq127 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have qq132 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq3) qq8
                                              have qq133 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup qq3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq3) (⟨0, 1, 0⟩) qq127) qq8 qq128 (@Cash.Proof.z (Hy ℝ)
                                                (Tropic.X.NF.setup qq3)) qq8 qq131 qq132
                                              have qq134 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq3 qq5 qq14) (Tropic.X.NF.atom qq3 qq5) (Tropic.X.NF.atom qq3 qq14) qq133
                                              have qq135 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub qq3 qq5 qq14) (@QN_cast _))
                                              have qq136 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq3) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq3))
                                              have qq137 := @Cash.Proof.both _ (Tropic.X.NF.setup qq3) _ _ _ _ _ _ _ qq131 qq117 qq136
                                              have qq138 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ qq5 _ _ _ qq134 qq135) qq137
                                              have qq139 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq3) qq118
                                              have qq140 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup qq3) qq128 qq118 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq3) (⟨0, 1, 0⟩) qq127) (@Cash.Proof.z (Hy ℝ)
                                                (Tropic.X.NF.setup qq3)) qq118 qq131 qq139
                                              have qq146 := fun (qq1 : ¬Grow (Scale.R.val (peak G)) (hintCast pathRad) 1) => have qq112 := (fun (qq109 : ¬Tropic.Cmp qq3 qq16 qq6 qq5) =>
                                                have qq110 := (Tropic.X.D.small qq3 false qq6 false qq5 qq8 (Tropic.X.NF.atom qq3 qq5) qq109 :); (@Tropic.Step.cmp_z.{0} qq3 qq24 qq6 qq19 qq1
                                                (Tropic.X.D.donePos qq3 false qq6 qq8 qq110 qq13) :) :); have qq113 := (Tropic.Mag.weak qq3 qq26 qq28 qq16 qq6 (Tropic.Pack.spot (Nat.pow 11 8))
                                                (Tropic.spot_intro qq3 qq26 8 qq6 11 rfl rfl) qq5 (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.spot_intro qq3 qq26 9 qq5 11 rfl rfl) (Classical.byContradiction qq112)
                                                (Tropic.Step.cmp_z qq3 qq24 qq6 qq19 qq1) (Tropic.Mag.leftMark _ _ _ _ qq29) :); have qq121 := (fun (qq114 : Tropic.Good qq3 false false qq5) =>
                                                have qq116 := (Tropic.X.D.good qq3 true qq6 true qq5 qq8 (Tropic.X.NF.atom qq3 qq5) (Tropic.Step.of_zero qq3 qq5 true qq114) :);
                                                have qq119 := (Tropic.X.D.negate qq3 true qq6 qq8 qq118 qq116 qq117 :); have qq120 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ qq9 qq13)
                                                (Tropic.X.D.doneNeg _ _ _ _ _ qq119 qq13 qq115) :); (Tropic.Step.cmp_z qq3 qq24 qq6 qq19 qq1 qq120 :) :); have qq126 := (fun (qq15 : Tropic.Cmp qq3 qq16 qq5 qq14) =>
                                                have qq122 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq3 qq26 9 qq5 11 rfl rfl) _ _ (Tropic.spot_intro qq3 qq26 5 qq14 11 rfl rfl) qq15 qq121 (Tropic.Mag.leftMark _ _ _ _ qq29) :);
                                                have qq123 := (Tropic.Mag.plus _ _ _ _ qq34 _ (Tropic.Mag.plus _ _ _ _ qq113 _ qq122) :); have qq124 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq3 qq26 4 qq19 11 rfl rfl) _ _
                                                (Tropic.spot_intro qq3 qq26 8 qq6 11 rfl rfl) qq1 qq22 _ (Tropic.Mag.plus _ _ _ _ qq108 _ qq123) (@Tropic.checked qq3 qq26 _ 11 rfl (@Eq.refl Bool true)) :);
                                                have qq125 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq38 qq107) qq124 :); (Tropic.Mag.finish _ _ qq125 :) :); have qq129 := (Tropic.X.D.small qq3 true qq5 true qq14 qq128
                                                (Tropic.X.NF.atom qq3 qq14) qq126 :); have qq141 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ qq129 qq130) qq138 qq140 :); have qq142 := (Tropic.X.D.doneNeg _ _ _ _ _ qq141
                                                (Tropic.X.NF.atom qq3 qq5) qq115 :); have qq143 := (Tropic.X.D.good qq3 true qq6 true qq5 qq8 (Tropic.X.NF.atom qq3 qq5) qq142 :); have qq144 := (Tropic.X.D.doneNeg _ _ _ _ _
                                                (Tropic.X.D.negate _ _ _ _ _ qq143 qq117) qq13 qq115 :); have qq145 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ qq9 qq13) qq144 :);
                                                (Tropic.Step.cmp_z qq3 qq24 qq6 qq19 qq1 qq145 :)
                                              exact Classical.byContradiction qq146))
  have f (b q s) : Fold (peak G) (d.atom b q s) (P b q s) :=
    ⟨by exact fun I => Plot.app (Plot.app (Plot.app (legal_atom d I) (legal_auto b I)) (legal_auto q I))
          (legal_auto s I),by exact fun I => Plot.app (Plot.app (Plot.app (l I) (legal_auto b I)) (legal_auto q I)) (legal_auto s I), by rw [zero],fun _ _ => (whole ..).mild,fun _ => by rw [step]⟩
  let e : Deck E := {
    bay := d.bay
    tok := fun t => route _
      (d.base · (isnd t))
      (fun r => P (ifst r) (ifst (isnd r)) (isnd t) (hval (isnd (isnd r))))
      (ifst t)
    legal := by unfold route; exact fun I => plot_fun fun J r x a => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J) (legal_auto Bit J)) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2)
                  (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                  (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) (Reads ×ᵢ Row)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2)
                  (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                  (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Name) Bit) J) ‹Plot x›))))) (legal_auto plus J)) (Plot.app (Plot.app (legal_base d J) (Transfer.Prog.plot_read
                  ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
                  ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Reads) Row) J) (Transfer.Prog.plot_read
                  ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
                  ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) (Reads ×ᵢ Row)) J) (Transfer.Prog.plot_read
                  ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
                  ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Name) Bit) J) ‹Plot x›))))))) (Transfer.Prog.plot_read
                  ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
                  ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Name) Bit) J) ‹Plot x›))) (Plot.app (Plot.app (Plot.app
      (Plot.app (l J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto
      (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit)
         (Page ×ᵢ EndPos)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Reads) Row) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) (Reads ×ᵢ Row)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Name) Bit) J) ‹Plot x›))))))))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Page) EndPos) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) (Page ×ᵢ EndPos)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Reads) Row) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
      (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit)
        (Reads ×ᵢ Row)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Name) Bit) J) ‹Plot x›))))))))))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Name) Bit) J) ‹Plot x›))) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (N + 1)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Page) (HFin (N + 1))) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) (Page ×ᵢ HFin (N + 1))) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Reads) Row) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) (Reads ×ᵢ Row)) J) (Transfer.Prog.plot_read
      ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Name) Bit) J) ‹Plot x›)))))))))))))
    wave := by
      intro t s; simp [route]; split
      · exact d.base_wave ..
      · exact ⟨(f ..).beam smallCard (f ..) (fun _ => (d.atom_wave ..).beam)
          _ (by (suffices q0 : ∀ (capture : ℕ), ∀ (x19 : ℕ), ∀ (x20 : @Prod Bool (@Prod (Finset (Bool × Fin capture)) (@Prod Bool (@Prod ((Fin capture) → @Fin (@HAdd.hAdd ℕ ℕ ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ (x19 + x19) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ capture (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))))))), x20.2.2.2.2.val ≤ capture from (by
                    set_option backward.isDefEq.respectTransparency false in
                    let q6 := GermKit.U.standard Type
                    let q16 := cap + cap
                    let q17 := q16 + 1
                    let q25 := q17 + 1
                    let q32 := N + 1
                    let q46 := HFin q32
                    let q47 := ProdObj Page q46
                    let q48 := isnd (isnd t)
                    let q49 := isnd (isnd q48)
                    have q99 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :); have q97 := (fun
                      (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 506000000) q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.rep_readType _
                      (fun ρ => Fin ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q2 i)) q7 q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q10 :);
                      have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Pairing _ (fun i => Bool × Fin (q2 i)) (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q12 :);
                      have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Reads _ (fun i => Finset (Bool × Fin (q2 i))) (@Transfer.Prog.models_empty q1) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _
                      (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q9 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat N 1) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ q8
                      (@Transfer.tr_std q1 ℕ 1)) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q32 _ (fun i => q2 i + 1) (@Transfer.Prog.models_empty q1) q31 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ =>
                      Fin ρ.2) _ _ q33 :); have q95 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (QN 503600000) q4) => have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat cap cap) _
                      (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q4 (@Transfer.Prog.models_empty q1) q5) q5) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _
                      (fun i => q4 i + q4 i) (@Transfer.Prog.models_empty q1) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q19 (@Transfer.tr_std q1 ℕ 1) :);
                      have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q16 1) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q17 _ (fun i => q4 i + q4 i + 1)
                      (@Transfer.Prog.models_empty q1) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q22 (@Transfer.tr_std q1 ℕ 1) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _
                      (@instAddHy._proof_1 ℕ instAddNat q17 1) _ q23 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q25 _ (fun i => q4 i + q4 i + 1 + 1) (@Transfer.Prog.models_empty q1) q24 :);
                      have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Cell _ (fun i => Fin (q4 i + q4 i + 1 + 1)) q15 q27 :);
                      have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Page _ (fun i => Fin (q2 i) → Fin (q4 i + q4 i + 1 + 1))
                      (@Transfer.Prog.models_empty q1) q29 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ EndPos _ (fun i => Fin (q2 i + 1)) q30 q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ =>
                      ρ.1.2 × ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (ProdObj Page EndPos) _ (fun i => (Fin (q2 i) → Fin (q4 i + q4 i + 1 + 1)) × Fin (q2 i + 1)) q7 q36 :);
                      have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Row _ (fun i => Bool × (Fin (q2 i) → Fin (q4 i + q4 i + 1 + 1)) × Fin
                      (q2 i + 1)) q14 q38 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (ProdObj Reads Row) _ (fun i => Finset (Bool × Fin
                      (q2 i)) × Bool × (Fin (q2 i) → Fin (q4 i + q4 i + 1 + 1)) × Fin (q2 i + 1)) q7 q40 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q41 :); have q94 := (fun (q43 : Reidx q1)
                      (q44 : (i : ShelfModel.Sample) → Bool × Finset (Bool × Fin (q2 (q43.run i))) × Bool × (Fin (q2 (q43.run i)) → Fin (q4 (q43.run i) + q4 (q43.run i) + 1 + 1)) × Fin (q2 (q43.run i) + 1)) (q45 : Rep q43.stage t q44) =>
                      have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat N 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                      (@Transfer.Prog.models_empty q43.stage) (@Rep.reidx q1 _ _ _ q2 q3 q43)) (@Transfer.tr_std _ ℕ _)) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q32 _ (fun i => q2 (q43.run i) + 1)
                      (@Transfer.Prog.models_empty q43.stage) q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q2 (q43.run i))) (@Transfer.Prog.models_empty q43.stage)
                      (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q43.stage) (@Rep.reidx q1 _ _ _ q2 q3 q43))) :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _
                      (@instAddHy._proof_1 ℕ instAddNat cap cap) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q43.stage) (@Rep.reidx q1 _ _ _ q4 q5 q43))
                      (@Rep.reidx q1 _ _ _ q4 q5 q43)) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ (fun i => q4 (q43.run i) + q4 (q43.run i)) (@Transfer.Prog.models_empty q43.stage) q53 :);
                      have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q54 (@Transfer.tr_std q43.stage ℕ 1) :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _
                      (@instAddHy._proof_1 ℕ instAddNat q16 1) _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q17 _ (fun i => q4 (q43.run i) + q4 (q43.run i) + 1) (@Transfer.Prog.models_empty q43.stage) q56 :);
                      have q58 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q57 (@Transfer.tr_std q43.stage ℕ 1) :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _
                      (@instAddHy._proof_1 ℕ instAddNat q17 1) _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q25 _ (fun i => q4 (q43.run i) + q4 (q43.run i) + 1 + 1)
                      (@Transfer.Prog.models_empty q43.stage) q59 :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Cell _ (fun i => Fin (q4
                      (q43.run i) + q4 (q43.run i) + 1 + 1)) q52 q61 :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Page _ (fun i => Fin (q2
                      (q43.run i)) → Fin (q4 (q43.run i) + q4 (q43.run i) + 1 + 1)) (@Transfer.Prog.models_empty q43.stage) q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q46 _ (fun i => Fin (q2 (q43.run i) + 1)) q64
                      (@Transfer.Prog.rep_readType _ _ _ _ _ q51) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q43.stage) (@Transfer.tr_std q43.stage Type Bool) :);
                      have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q2 (q43.run i))) q66 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                      (@Transfer.Prog.models_empty q43.stage) (@Rep.reidx q1 _ _ _ q2 q3 q43))) :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ =>
                      Type) q6 _ Pairing _ (fun i => Bool × Fin (q2 (q43.run i))) (@Transfer.Prog.models_empty q43.stage) q68 :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q69 :);
                      have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Reads _ (fun i => Finset (Bool × Fin (q2 (q43.run i)))) (@Transfer.Prog.models_empty q43.stage) q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ =>
                      Type) q6 _ (ProdObj Page EndPos) _ (fun i => (Fin (q2 (q43.run i)) → Fin (q4 (q43.run i) + q4 (q43.run i) + 1 + 1)) × Fin (q2 (q43.run i) + 1)) q66 (@Transfer.Prog.rep_readType _ _ _ _ _
                      (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ q64 (@Transfer.Prog.rep_readType _ _ _ _ _ q51))) :); have q73 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q72 :); have q74 := (Transfer.Prog.models_push _
                      (fun ρ => Type) q6 _ Row _ (fun i => Bool × (Fin (q2 (q43.run i)) → Fin (q4 (q43.run i) + q4 (q43.run i) + 1 + 1)) × Fin (q2 (q43.run i) + 1)) q71 q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _
                      (ProdObj Reads Row) _ (fun i => Finset (Bool × Fin (q2 (q43.run i))) × Bool × (Fin (q2 (q43.run i)) → Fin (q4 (q43.run i) + q4 (q43.run i) + 1 + 1)) × Fin (q2 (q43.run i) + 1)) q66
                      (@Transfer.Prog.rep_readType _ _ _ _ _ q74) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) (ProdObj Bit (ProdObj Reads Row)) _ t _ q44 q75 q45 :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _
                      (@isnd._proof_1 Bit (ProdObj Reads Row) t) _ q76 :); have q78 := (@Transfer.Prog.models_push q43.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (ProdObj Reads Row) (Transfer.Prog.push
                      ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty Reads) Row) (isnd t) (fun i => ⟨⟨PUnit.unit, Finset (Bool × Fin (q2 (q43.run i)))⟩, Bool × (Fin (q2
                      (q43.run i)) → Fin (q4 (q43.run i) + q4 (q43.run i) + 1 + 1)) × Fin (q2 (q43.run i) + 1)⟩) (fun i => (q44 i).2) q74 q77 :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 Reads Row (isnd t)) _ q78 :);
                      have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q47 _ (fun i => (Fin (q2 (q43.run i)) → Fin (q4 (q43.run i) + q4 (q43.run i) + 1 + 1)) × Fin (q2 (q43.run i) + 1)) q66
                      (@Transfer.Prog.rep_readType _ _ _ _ _ q65) :); have q81 := (@Transfer.Prog.models_push q43.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (ProdObj Bit q47) (Transfer.Prog.push
                      ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty Bit) q47) q48 (fun i => ⟨⟨PUnit.unit, Bool⟩, (Fin (q2 (q43.run i)) → Fin (q4 (q43.run i) + q4
                      (q43.run i) + 1 + 1)) × Fin (q2 (q43.run i) + 1)⟩) (fun i => (q44 i).2.2) q80 q79 :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 Bit q47 q48) _ q81 :);
                      have q83 := (@Transfer.Prog.models_push q43.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) q47 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                      Type) q6 Transfer.Prog.empty Page) q46) (isnd q48) (fun i => ⟨⟨PUnit.unit, Fin (q2 (q43.run i)) → Fin (q4 (q43.run i) + q4 (q43.run i) + 1 + 1)⟩, Fin (q2 (q43.run i) + 1)⟩) (fun i => (q44 i).2.2.2) q65 q82 :);
                      have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 Page q46 (isnd q48)) _ q83 :); have q85 := (@Transfer.Prog.models_push q43.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q46
                      (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q32) q49 (fun i => ⟨PUnit.unit, q2 (q43.run i) + 1⟩) (fun i => (q44 i).2.2.2.2) q51 q84 :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _
                      (@hval._proof_1 q32 q49) _ q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q49) _ (fun i => (q44 i).2.2.2.2.val) (@Transfer.Prog.models_empty q43.stage) q86 :);
                      have q88 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q2 (q43.run i)) q87 (Rep.reidx q3 q43) :); have q89 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q88 :); have q92 := (fun
                      (q90 : ShelfModel.Sample) => q0 (q2 (q43.run q90)) (q4 (q43.run q90)) (q44 q90) :); (Transfer.doneBase q43.stage _ (Transfer.finish _ _ q89 q92) :) :); (Transfer.discharge _ _ Name _ _ q42 q94 :) :);
                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q95 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q97 :)
                    exact Transfer.doneClose _ _ q99); rename_i qc0; clear t qc0; intro capture capture t); omega),whole ..,whole ..⟩ }
  have eq : e.base = d.base := by
    funext r s; simp [e, base, route, readName]
  have path (b q s i) (h : i ≤ N) : e.path b q s i = P b q s i := by
    have : hval (endPos i) = i := by (suffices qqq0 : ∀ (i capture : ℕ), i ≤ capture → Fin.val (n := capture + OfNat.ofNat (nat_lit 1)) (⟨min i capture, endPos._proof_1 (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun
                                        (ρ : PUnit.{1}) => ℕ) PUnit.unit capture) i)⟩ : Fin (capture + OfNat.ofNat (nat_lit 1))) = i from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         have qq25 := fun (qq1 : ShelfModel.Stage) => have qq23 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 i qq2) => have qq6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ qq2
                                           (@Transfer.Prog.models_empty qq1) qq3 :); have qq21 := (fun (qq4 : ShelfModel.Sample → ℕ) (qq5 : Rep qq1 (QN 506000000) qq4) => have qq7 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                           (fixed ℕ) _ N _ qq4 qq6 qq5 :); have qq8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq7 :); have qq20 := (fun (qq9 : Reidx qq1) (qq10 : ∀ (i : ShelfModel.Sample), qq2
                                           (qq9.run i) ≤ qq4 (qq9.run i)) => have qq11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat N 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _
                                           (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq9.stage) (@Rep.reidx qq1 _ _ _ qq4 qq5 qq9)) (@Transfer.tr_std _ ℕ _)) :); have qq12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                           (N + 1) _ (fun i => qq4 (qq9.run i) + 1) (@Transfer.Prog.models_empty qq9.stage) qq11 :); have qq13 := (Transfer.Prog.rep_read _ _ _ _ _ (endPos._proof_2 i) _
                                           (@Transfer.Prog.models_push _ _ _ _ _ i _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq9.stage) (@Rep.reidx qq1 _ _ _ qq4 qq5 qq9))
                                           (@Rep.reidx qq1 _ _ i qq2 qq3 qq9)) :); have qq14 := (@Transfer.Prog.models_push qq9.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin (N + 1)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                           (fixed ℕ) Transfer.Prog.empty (N + 1)) (endPos i) (fun i => ⟨PUnit.unit, qq4 (qq9.run i) + 1⟩) (fun i => ⟨min (qq2 (qq9.run i)) (qq4 (qq9.run i)), endPos._proof_1 ⟨⟨PUnit.unit, qq4
                                           (qq9.run i)⟩, qq2 (qq9.run i)⟩⟩) qq12 qq13 :); have qq15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (N + 1) (endPos i)) _ qq14 :); have qq16 := (Transfer.tr_eq _ _ (hval
                                           (endPos i)) _ _ _ qq15 (Rep.reidx qq3 qq9) :); have qq18 := (fun (qq17 : ShelfModel.Sample) => qqq0 _ _ (qq10 qq17) :); (Transfer.doneBase qq9.stage _ (Transfer.finish _ _ qq16 qq18) :) :);
                                           (Transfer.dischargeProof _ _ _ h _ qq8 qq20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq21 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq23 :)
                                         exact Transfer.doneClose _ _ qq25); clear i h; intro i capture h); simpa
    simp [Deck.path, e, route, pathName,this]
  refine ⟨e,eq,?_,⟨?_,?_⟩⟩
  · intro t; dsimp [e, route]; split
    · exact (x _).mono (by (set_option backward.isDefEq.respectTransparency false in
                            let q3 := fixed ℝ
                            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q5 : Tropic.Kit := { K := NSA.Obj.El q3, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                            let q6 := Tropic.Step.one q5
                            have q8 := fun (q2 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                            let q9 := Q 507100000
                            let q11 := Tropic.Step.zero q5
                            have q13 := fun (q10 : Tropic.Good q5 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q5 true true q9) (Tropic.Op.ltNot q5 q11 q9) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q9 true q10)
                            let q14 := Q 507300000
                            let q15 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q9) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q9) fun h => q14) }
                            have q16 := Tropic.spot_intro q5 q15 2 (Tropic.Step.cost q5 q9) 9 rfl rfl
                            let q17 := Tropic.Step.two q5
                            have q18 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 q17 q9)
                            have q19 := Tropic.Mag.weak _ _ _ q17 _ _ (Tropic.spot_intro q5 q15 1 q9 9 rfl rfl) _ _ q16 (Tropic.Step.cost_lb q5 q9) q13 (Tropic.Mag.leftMark _ _ _ _ q18)
                            have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 2 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ (@Tropic.Mag.rootMark q5 _))) _ q19
                            have q21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 9 rfl rfl))) _ q20
                            have q22 := @Iff.mp _ (¬Tropic.Cmp q5 q17 q9 q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                            have q23 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                            have q24 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q9 9 rfl rfl) q22 q8 _ q21 q23
                            let q26 : (Hy ℝ) := hintCast (hnatCast (QN 507100000))
                            let q27 : (Hy ℝ) := hintCast (hnatCast (QN 507300000))
                            let q28 : (Hy ℝ) := hnatCast (QN 507100000)
                            have q29 := Tropic.Op.aliasEq q5 q26 q28 (Cash.NSARules.int_nat (QN 507100000))
                            let q30 := @Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q28 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                            have q31 := @Cash.Proof.epsL (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q30
                            have q32 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 (@Eq.refl Bool true)
                            let q33 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q30
                            have q34 := Tropic.X.NF.scale q5 q28 q26 q33 q33 0 1 0 0 (@Eq.refl Bool true) q29 (Tropic.X.NF.atom q5 q28) q32
                            let q35 : (Hy ℝ) := hnatCast (QN 507300000)
                            have q36 := Tropic.Op.aliasEq q5 q27 q35 (Cash.NSARules.int_nat (QN 507300000))
                            let q37 := @Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q35 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                            have q38 := @Cash.Proof.epsL (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q37
                            have q39 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 (@Eq.refl Bool true)
                            let q40 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q37
                            have q41 := Tropic.X.NF.scale q5 q35 q27 q40 q40 0 1 0 0 (@Eq.refl Bool true) q36 (Tropic.X.NF.atom q5 q35) q39
                            have q42 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q43 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q33
                            let q44 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q37
                            have q45 := @Cash.Proof.left0 (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q44 q33 q40 (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) q33 q42 q43
                            have q46 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q26 q27) q34 q41 q45
                            let q51 := @Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q9 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                            have q52 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            let q53 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q51
                            let q55 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q51
                            have q56 := @Cash.Proof.ajs (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q44 q55
                            let q57 := @Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q55 q44
                            have q58 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q57 q33
                            have q59 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q56 q58
                            have q61 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q51 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q62 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q61 q43
                            have q63 := Tropic.X.NF.sub q5 q28 q9 (Tropic.Op.sub q5 q28 q9) q33 q53 (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q55 q33) (Tropic.Op.subRow q5 q28 q9) (Tropic.X.NF.atom q5 q28)
                              (Tropic.X.NF.atom q5 q9) q62
                            have q64 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q28 q9) (@QN_cast _))
                            have q65 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q66 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                            let q67 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q30
                            have q68 := @Cash.Proof.both (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q55 q33 q53 q67 (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) (@Cash.Proof.z
                              (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) q61 q65 q66
                            have q69 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q14 _ _ _ q63 q64) q68
                            let q70 := @Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q14 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                            have q71 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q70 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q72 := @Cash.Proof.azr (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q40
                            let q73 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q70
                            have q74 := @Cash.Proof.left1 (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q40 q73 (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q70) (@Cash.Proof.z (NSA.Obj.El q3)
                              (Tropic.X.NF.setup q5)) q40 q71 q72
                            have q75 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q35 q14) (Tropic.X.NF.atom q5 q35) (Tropic.X.NF.atom q5 q14) q74
                            have q76 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q35 q14) (@QN_cast _))
                            have q77 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q53 q40
                            have q78 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q67 q73
                            let q79 := @Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q53 q40
                            let q80 := @Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q67 q73
                            have q81 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q79 q80
                            have q82 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q77 q78 q81
                            have q83 := Tropic.X.D.plus _ _ _ _ _ _ q69 (Tropic.X.D.good _ _ q14 _ _ _ q75 q76) q82
                            have q84 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q61 q42 q66
                            have q85 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q73
                            have q86 := @Cash.Proof.right0 (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q67 q73 q33 (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) q73 q65 q85
                            have q87 := @Cash.Proof.both (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q57 q33 q79 q80 (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) q73 q73 q84 q86 q85
                            have q92 := @Nat.le_of_ble_eq_true (Nat.succ 507100000) 507300000 rfl
                            have q93 := @Iff.mp _ (¬Tropic.Cmp q5 q9 q14 q6) (@Iff.refl _) (Q_gap q92)
                            have q96 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                              (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus
                              (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))))) 9 rfl rfl
                            have q99 := fun (q1 : ¬rawRad ≤ pathRad) => have q49 := (fun (q47 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q26 q27)) => q1 (@Iff.mpr _ _ (@Tropic.X.Map.weak q5 _ _ _ _)
                              (@Tropic.Step.sign_cover q5 _ q47)) :); have q50 := (Tropic.X.D.good _ _ q14 _ _ _ q46 (Classical.byContradiction q49) :); have q91 := (fun (q25 : ¬Tropic.Cmp q5 q17 q14 q9) =>
                              have q54 := (Tropic.X.D.small q5 true q14 true q9 q53 (Tropic.X.NF.atom q5 q9) q25 :); have q60 := (Tropic.X.D.plus _ _ _ _ _ _ q50 (Tropic.X.D.negate _ _ _ _ _ q54 q52) q59 :);
                              have q88 := (Tropic.X.D.plus q5 true q14 (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q57 q33) (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q79 q80) q73 q60 q83 q87 :);
                              have q89 := (Tropic.X.D.doneNeg _ _ _ _ _ q88 (Tropic.X.NF.atom q5 q14) q71 :); (@Iff.mp (0 < q14) (¬Tropic.Good q5 true true q14) (Tropic.Op.ltNot q5 q11 q14) (@And.left _ _ (@Q_large _)) q89 :) :);
                              have q94 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 3 q14 9 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q9 9 rfl rfl) (Classical.byContradiction q91) (Tropic.Step.cmp_z _ _ _ _ q93)
                              (Tropic.Mag.leftMark _ _ _ _ q18) :); have q95 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q15 _ _ (@Tropic.Mag.ofUnit q5 q15 _ _ (@Tropic.Mag.ofOne q5 q15 _ (Tropic.spot_intro q5 q15 0 q6 9 rfl rfl))) _
                              (@Tropic.Mag.marked q5 q15 _ q9 _ q16 (@Tropic.Mag.rightMark q5 _ q17 q9 q18))) _ (Tropic.Mag.plus _ _ _ _ q19 _ q94) :); have q97 := (Tropic.Mag.forceOut _ _ _ _ _ _
                              (Tropic.spot_intro q5 q15 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q15 3 q14 9 rfl rfl) q93 q8 _ q95 q96 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q24 q97) :)
                            exact Classical.byContradiction q99))
    · exact box _ _ _ _
  · intro b q s; rw [path _ _ _ _ (by (suffices qqq0 : ∀ (capture : ℕ), @LE.le ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) capture from (by
                                          set_option backward.isDefEq.respectTransparency false in
                                          have qq11 := fun (qq1 : ShelfModel.Stage) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty qq1) (@Transfer.tr_std qq1 ℕ 0) :);
                                            have qq9 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 (QN 506000000) qq2) => have qq5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ qq2 qq4 qq3 :);
                                            have qq6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq5 :); have qq8 := (Transfer.finish _ _ qq6 (fun (qq7 : ShelfModel.Sample) => qqq0 (qq2 qq7)) :);
                                            (Transfer.doneBase qq1 _ qq8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq9 :)
                                          exact Transfer.doneClose _ _ qq11); intro capture); omega),zero]
  · have ea : e.atom = d.atom := by unfold atom a Deck.x; rw [eq]
    intro b q s i
    rw [path _ _ _ _ (by (suffices qqq0 : ∀ (capture : ℕ), ∀ (x24 : Fin capture), @LE.le ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ x24.val (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) capture from (by
                             set_option backward.isDefEq.respectTransparency false in
                             have qq23 := fun (qq1 : ShelfModel.Stage) => have qq21 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 (QN 506000000) qq2) => have qq19 := (fun (qq4 : Reidx qq1) (qq5 : (i : ShelfModel.Sample) → Fin (qq2
                               (qq4.run i))) (qq6 : Rep qq4.stage i qq5) => have qq7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => qq2 (qq4.run i)) (@Transfer.Prog.models_empty qq4.stage) (Rep.reidx qq3 qq4) :);
                               have qq8 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin N) _ i _ qq5 qq7 qq6 :); have qq9 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 N i) _ qq8 :); have qq10 := (Transfer.Prog.models_push _
                               (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (qq5 i).val) (@Transfer.Prog.models_empty qq4.stage) qq9 :); have qq11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) qq10
                               (@Transfer.tr_std qq4.stage ℕ 1) :); have qq12 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval i) 1) _ qq11 :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                               (hval i + 1) _ (fun i => (qq5 i).val + 1) (@Transfer.Prog.models_empty qq4.stage) qq12 :); have qq14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => qq2 (qq4.run i)) qq13
                               (Rep.reidx qq3 qq4) :); have qq15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq14 :); have qq17 := (fun (qq16 : ShelfModel.Sample) => qqq0 (qq2 (qq4.run qq16)) (qq5 qq16) :);
                               (Transfer.doneBase qq4.stage _ (Transfer.finish _ _ qq15 qq17) :) :); (Transfer.discharge _ _ (HFin N) _ _ (@Transfer.Prog.rep_readType qq1 _ _ _ _ (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ _ _ qq2
                               (@Transfer.Prog.models_empty qq1) qq3)) qq19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq21 :)
                             exact Transfer.doneClose _ _ qq23); clear i; intro capture i); omega),path _ _ _ _ (by (suffices qqq0 : ∀ (capture : ℕ) (i : Fin capture), i.val ≤ capture from (by
                                                                                                                        set_option backward.isDefEq.respectTransparency false in
                                                                                                                        have qq20 := fun (qq1 : ShelfModel.Stage) => have qq18 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1
                                                                                                                          (QN 506000000) qq2) => have qq16 := (fun (qq4 : Reidx qq1) (qq5 : (i : ShelfModel.Sample) → Fin (qq2 (qq4.run i)))
                                                                                                                          (qq6 : Rep qq4.stage i qq5) => have qq7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => qq2
                                                                                                                          (qq4.run i)) (@Transfer.Prog.models_empty qq4.stage) (Rep.reidx qq3 qq4) :); have qq8 := (Transfer.Prog.models_push _
                                                                                                                          (fun ρ => Fin ρ.2) (HFin N) _ i _ qq5 qq7 qq6 :); have qq9 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                                                          (@hval._proof_1 N i) _ qq8 :); have qq10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i =>
                                                                                                                          (qq5 i).val) (@Transfer.Prog.models_empty qq4.stage) qq9 :); have qq11 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                                                                          (fixed ℕ) _ N _ (fun i => qq2 (qq4.run i)) qq10 (Rep.reidx qq3 qq4) :); have qq12 := (Transfer.Prog.tr_readProp _
                                                                                                                          (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq11 :); have qq14 := (fun (qq13 : ShelfModel.Sample) => qqq0 (qq2 (qq4.run qq13))
                                                                                                                          (qq5 qq13) :); (Transfer.doneBase qq4.stage _ (Transfer.finish _ _ qq12 qq14) :) :); (Transfer.discharge _ _
                                                                                                                          (HFin N) _ _ (@Transfer.Prog.rep_readType qq1 _ _ _ _ (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ _ _ qq2
                                                                                                                          (@Transfer.Prog.models_empty qq1) qq3)) qq16 :) :);
                                                                                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq18 :)
                                                                                                                        exact Transfer.doneClose _ _ qq20); clear i; intro capture i); omega),step,ea]

variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}

private def back (v : Bank) (n : ℕˢ) : Bank :=
  Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × Fin (delta% (delta% ρ.1).2)) (fun ρ => Fin (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => if h : (delta% (delta% ρ.1).2) < (delta% (delta% (delta% ρ.1).1).2) then
    ⟨(delta% (delta% ρ.1).2), h⟩ else (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin (delta% (delta% ρ.1).2)) Bank (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
    (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 506000000)) n) v) Bank (by
      (set_option backward.isDefEq.respectTransparency false in
       have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 506000000) q2) => have q17 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q15 := (fun (q6 : Reidx q1)
         (q7 : (i : ShelfModel.Sample) → Fin (q2 (q6.run i))) (q8 : Rep q6.stage v q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 506000000) _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage)
         (Rep.reidx q3 q6) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q6.run i)) q9 (Rep.reidx q5 q6) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2) Bank _ v _ q7 q10 q8 :);
         have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q12 :);
         have q14 := (@Transfer.Prog.fits q6.stage ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × Fin ρ.1.2) (fun ρ => Fin ρ.1.1.2) (fun ρ => if h : ρ.1.2 < ρ.1.1.2 then ⟨ρ.1.2, h⟩ else ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ)
         (fun ρ => Fin ρ.1.2) Bank (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 506000000)) n) v) Bank (fun i => ⟨⟨⟨PUnit.unit, q2
         (q6.run i)⟩, q4 (q6.run i)⟩, q7 i⟩) q11 q13 :); (Transfer.doneBase q6.stage _ q14 :) :); (Transfer.discharge _ _ Bank _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2
         (@Transfer.Prog.models_empty q1) q3)) q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q19 :)
       exact Transfer.doneClose _ _ q21))

set_option maxHeartbeats 4000000 in
/-- Build programs via `Writes` (fixed room). -/
theorem write {d : Deck (room Ω pos)} {O} (st : Stack O V) (w : Writes O)
    (x : d.Box rawRad) : Ready d := by
  let v : Bank := Classical.ofNonempty
  have := fits_page.test
  let work (t : Bit ×ᵢ Page ×ᵢ Bit ×ᵢ Ω) (n : ℕˢ) : V.Flag :=
    d.atom (ifst t) (ifst (isnd t)) (ifst (isnd (isnd t))) (back v n)
      (isnd (isnd (isnd t)))
  obtain ⟨X,l,box,zero,step⟩ := w _ st _ N atomRad
    (by unfold iterCap; (set_option backward.isDefEq.respectTransparency false in
                         let q3 := fixed ℝ
                         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q5 : Tropic.Kit := { K := NSA.Obj.El q3, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                         let q6 := Tropic.Step.one q5
                         have q8 := fun (q2 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                         let q9 := Q 509999999
                         have q10 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 509999999 rfl
                         let q11 := Q 506000000
                         have q12 := @Iff.mp _ (¬Tropic.Cmp q5 q11 q9 q6) (@Iff.refl _) (Q_gap q10)
                         let q13 := Slack 680000000
                         let q14 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q9) fun h => Tropic.Step.cost q5 q9)) (Tropic.fork q5 3 (fun h => q13)
                           (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q11) fun h => q11)) }
                         have q15 := Tropic.spot_intro q5 q14 2 (Tropic.Step.cost q5 q9) 9 rfl rfl
                         let q16 := Tropic.Step.two q5
                         have q17 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q16 q11) q9)
                         have q18 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q17)
                         have q19 := Tropic.Mag.weak _ _ _ q16 _ _ (Tropic.spot_intro q5 q14 1 q9 9 rfl rfl) _ _ q15 (Tropic.Step.cost_lb q5 q9) (Tropic.Step.cmp_z _ _ _ _ q12) q18
                         have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 2 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ (@Tropic.Mag.rootMark q5 _))) _ q19
                         have q21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 9 rfl rfl))) _ q20
                         have q22 := @Iff.mp _ (¬Tropic.Cmp q5 q16 q9 q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                         have q23 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                         have q24 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q9 9 rfl rfl) q22 q8 _ q21 q23
                         have q25 := Tropic.Mag.joinOut _ _ _ _ q24 (@Tropic.Mag.forceOut q5 q14 _ q11 q6 _ (Tropic.spot_intro q5 q14 0 q6 9 rfl rfl) q9 _ (Tropic.spot_intro q5 q14 1 q9 9 rfl rfl) q12 q8 _ q21 q23)
                         have q26 := @Iff.mp _ (¬Tropic.Cmp q5 q9 q13 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                         let q28 := Tropic.Step.zero q5
                         have q30 := fun (q27 : Tropic.Good q5 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q5 true true q11) (Tropic.Op.ltNot q5 q28 q11) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q11 true q27)
                         have q31 := Tropic.spot_intro q5 q14 4 (Tropic.Step.cost q5 q11) 9 rfl rfl
                         have q32 := Tropic.Mag.weak _ _ _ q16 _ _ (Tropic.spot_intro q5 q14 5 q11 9 rfl rfl) _ _ q31 (Tropic.Step.cost_lb q5 q11) q30 q18
                         let q35 : (Hy ℝ) := hnatCast (QN 506000000)
                         let q36 : (Hy ℝ) := hnatCast (SlackN 680000000)
                         let q39 := @Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q36 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                         have q40 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         let q41 := @Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q35 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                         let q42 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q41
                         have q43 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q42
                         have q44 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q40 q43
                         have q45 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q35 q36) (Tropic.X.NF.atom q5 q35) (Tropic.X.NF.atom q5 q36) q44
                         let q47 := @Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q11 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                         have q48 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         let q49 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q47
                         let q51 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q39
                         let q52 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q47
                         have q53 := @Cash.Proof.ajs (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q51 q52
                         have q54 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q52 q51) q42
                         have q55 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q53 q54
                         have q57 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q58 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q57 q43
                         have q59 := Tropic.X.NF.sub q5 q35 q11 (Tropic.Op.sub q5 q35 q11) q42 q49 (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q52 q42) (Tropic.Op.subRow q5 q35 q11) (Tropic.X.NF.atom q5 q35)
                           (Tropic.X.NF.atom q5 q11) q58
                         have q60 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q35 q11) (@QN_cast _))
                         have q61 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q62 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                         let q63 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q41
                         have q64 := @Cash.Proof.both (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q52 q42 q49 q63 (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) (@Cash.Proof.z
                           (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) q57 q61 q62
                         have q65 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q13 _ _ _ q59 q60) q64
                         have q66 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q13 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩)
                           (⟨1, 0, 0⟩) rfl
                         let q67 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q39
                         have q68 := @Cash.Proof.azr (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q67
                         have q69 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q66 q68
                         have q70 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q36 q13) (Tropic.X.NF.atom q5 q36) (Tropic.X.NF.atom q5 q13) q69
                         have q71 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q36 q13) (@SlackN_cast _))
                         have q72 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q49 q67
                         let q73 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q13 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5)))
                         have q74 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q63 q73
                         have q75 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q49 q67) (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q63 q73)
                         have q76 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q72 q74 q75
                         have q77 := Tropic.X.D.plus _ _ _ _ _ _ q65 (Tropic.X.D.good _ _ q13 _ _ _ q70 q71) q76
                         have q78 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q57 q40 q62
                         have q79 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q73
                         have q80 := @Cash.Proof.right0 (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q63 q73 q42 (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) q73 q61 q79
                         have q81 := @Cash.Proof.both (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q52 q51) q42 (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q49 q67)
                           (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q63 q73) (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) q73 q73 q78 q80 q79
                         have q87 := fun (q85 : Tropic.Good q5 false false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q5 true true q13) (Tropic.Op.ltNot q5 q28 q13) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q5 q13 true q85)
                         have q92 := fun (q1 : ¬N ≤ SlackN 680000000) => have q38 := (fun (q34 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q35 q36)) => q1 (@Iff.mpr _ _ (@Tropic.X.Map.weak q5 _ _ _ _)
                           (@Tropic.Step.sign_cover q5 _ q34)) :); have q46 := (Tropic.X.D.good _ _ q13 _ _ _ q45 (Classical.byContradiction q38) :); have q84 := (fun (q33 : ¬Tropic.Cmp q5 q16 q13 q11) =>
                           have q50 := (Tropic.X.D.small q5 true q13 true q11 q49 (Tropic.X.NF.atom q5 q11) q33 :); have q56 := (Tropic.X.D.plus _ _ _ _ _ _ q46 (Tropic.X.D.negate _ _ _ _ _ q50 q48) q55 :);
                           have q82 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q56 q77 q81) (Tropic.X.NF.atom q5 q13) q66 :); (@Iff.mp (0 < q13) (¬Tropic.Good q5 true true q13) (Tropic.Op.ltNot q5 q28 q13) (@And.left _ _
                           (@Slack_growth _)) q82 :) :); have q88 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 3 q13 9 rfl rfl) _ _ (Tropic.spot_intro q5 q14 5 q11 9 rfl rfl) (Classical.byContradiction q84) q87 q18 :);
                           have q89 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q14 _ _ (@Tropic.Mag.ofUnit q5 q14 _ _ (@Tropic.Mag.ofOne q5 q14 _ (Tropic.spot_intro q5 q14 0 q6 9 rfl rfl))) _ (@Tropic.Mag.marked q5 q14 _ q11 _
                           (@Tropic.spot_intro q5 q14 4 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 _ q16 q11 (Tropic.Mag.leftMark _ _ _ _ q17)))) _ (Tropic.Mag.plus _ _ _ _ q32 _ q88) :); have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _
                           (Tropic.spot_intro q5 q14 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q14 3 q13 9 rfl rfl) q26 q8 _ q89 (@Tropic.checked q5 q14 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q25 q90) :)
                         exact Classical.byContradiction q92)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                    have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                    let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                    have q4 := Tropic.X.Map.weak q3 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal 0 atomRad
                                                                    have q5 := Tropic.Op.subRow q3 (hintCast 0) (hintCast (hnatCast (QN 507200000)))
                                                                    let q6 := Tropic.Step.zero q3
                                                                    have q7 := Tropic.Op.aliasEq q3 (hintCast 0) q6 Cash.NSARules.int_zero
                                                                    have q8 := @Cash.Proof.mzr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.eps
                                                                      (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))
                                                                    have q9 := Tropic.X.NF.scale q3 q6 (hintCast 0) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ))
                                                                      (Tropic.X.NF.setup q3)) 0 1 0 0 rfl q7 rfl q8
                                                                    have q10 := Tropic.Op.aliasEq q3 (hintCast (hnatCast (QN 507200000))) (hnatCast (QN 507200000)) (Cash.NSARules.int_nat (QN 507200000))
                                                                    have q11 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast (QN 507200000))
                                                                      (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))
                                                                    have q12 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q3) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 (@Eq.refl Bool true)
                                                                    have q13 := Tropic.X.NF.scale q3 (hnatCast (QN 507200000)) (hintCast (hnatCast (QN 507200000))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩)
                                                                      (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast (QN 507200000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))))
                                                                      (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast (QN 507200000))
                                                                      (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))) 0 1 0 0 (@Eq.refl Bool true) q10 (Tropic.X.NF.atom q3 (hnatCast (QN 507200000))) q12
                                                                    have q14 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast (QN 507200000))
                                                                      (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                    have q15 := Tropic.X.D.good q3 true (Tropic.Op.sub q3 (hintCast 0) (hintCast (hnatCast (QN 507200000)))) false (hnatCast (QN 507200000)) (@Cash.Proof.leaf (NSA.Obj.El
                                                                      (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast (QN 507200000)) (nat_lit 1) (@Cash.Proof.eps
                                                                      (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))) (Tropic.X.NF.atom q3 (hnatCast (QN 507200000))) (Cash.NSARules.nat_nonneg (QN 507200000))
                                                                    have q16 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast (QN 507200000))
                                                                      (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                    have q17 := Tropic.X.D.doneNeg _ _ _ _ _ q15 (Tropic.X.NF.sub _ _ _ _ _ _ _ q5 q9 q13 q14) q16
                                                                    have q18 := @Iff.mpr _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (hintCast 0) (hintCast (hnatCast (QN 507200000))))) q4 q17
                                                                    exact Classical.byContradiction (fun (q1 : ¬0 ≤ atomRad) => q1 q18))) (by 
                                                          (set_option backward.isDefEq.respectTransparency false in
                                                           rename_i qi1 _ _ _
                                                           have q2 := @Nat.le_of_ble_eq_true (Nat.succ 507200000) 510000000 rfl
                                                           let q3 := fixed ℝ
                                                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                           let q5 : Tropic.Kit := { K := NSA.Obj.El q3, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                           let q6 := Q 507200000
                                                           let q7 := Q 510000000
                                                           let q8 := Tropic.Step.one q5
                                                           have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q7 q8) (@Iff.refl _) (Q_gap q2)
                                                           have q10 := Tropic.Step.cmp_link q5 (Scale.v G) q7 q8 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                           let q11 := QN 507200000
                                                           let q12 : (Hy ℝ) := hintCast (hnatCast q11)
                                                           let q13 : (Hy ℝ) := hnatCast q11
                                                           let q14 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => q7) fun h => q12)) (Tropic.fork q5 3 (fun h =>
                                                             Tropic.Step.cost q5 q6) (Tropic.fork q5 4 (fun h => q6) fun h => q13)) }
                                                           let q15 := Tropic.Step.two q5
                                                           have q16 := @Iff.mp _ (¬Tropic.Cmp q5 q15 q7 q8) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                           let q17 := Tropic.Mag.join q5 (Tropic.Mag.join q5 q15 q6) (Scale.v G)
                                                           have q18 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q17)
                                                           have q19 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 0 q8 11 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q9) q18
                                                           have q20 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                                             (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
                                                           have q21 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q8 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q7 11 rfl rfl) q16 q10 _ q19 q20
                                                           have q22 := Tropic.Mag.joinOut _ _ _ _ q21 (@Tropic.Mag.forceOut q5 q14 q17 q6 q8 _ (Tropic.spot_intro q5 q14 0 q8 11 rfl rfl) q7 _
                                                             (Tropic.spot_intro q5 q14 1 q7 11 rfl rfl) q9 q10 _ q19 q20)
                                                           have q23 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q14 0 q8 11 rfl rfl)
                                                           have q24 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q5 q17 _ _ (Tropic.Mag.rootMark q5 q17))
                                                           have q25 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q14 3 _ 11 rfl rfl) q24
                                                           have q26 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q17 _ q23) _ q25
                                                           have q29 := fun (q27 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _))
                                                             (Tropic.Step.of_zero q5 q6 true q27)
                                                           have q30 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q5 q17 _ _ (Tropic.Mag.rootMark q5 q17))
                                                           have q31 := Tropic.spot_intro q5 q14 3 (Tropic.Step.cost q5 q6) 11 rfl rfl
                                                           have q32 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q5 q14 4 q6 11 rfl rfl) _ _ q31 (Tropic.Step.cost_lb q5 q6) q29 q30
                                                           let q34 := @Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q13 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                                                           let q35 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q34
                                                           have q37 := Tropic.Op.aliasEq q5 q12 q13 (Cash.NSARules.int_nat q11)
                                                           have q38 := @Cash.Proof.epsL (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q34
                                                           have q39 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 (@Eq.refl Bool true)
                                                           have q40 := Tropic.X.NF.scale q5 q13 q12 q35 q35 0 1 0 0 (@Eq.refl Bool true) q37 (Tropic.X.NF.atom q5 q13) q39
                                                           have q45 := Tropic.X.D.good q5 true q12 false q13 q35 (Tropic.X.NF.atom q5 q13) (Cash.NSARules.nat_nonneg q11)
                                                           let q46 := @Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                                                           have q47 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                           have q48 := @Cash.Proof.azr (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q35
                                                           let q49 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q46
                                                           let q50 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q46
                                                           have q51 := @Cash.Proof.left1 (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q35 q49 q50 (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) q35 q47 q48
                                                           have q52 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q13 q6) (Tropic.X.NF.atom q5 q13) (Tropic.X.NF.atom q5 q6) q51
                                                           have q53 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q13 q6) (@QN_cast _))
                                                           have q54 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q55 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                                                           let q56 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q34
                                                           have q57 := @Cash.Proof.both (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q35 q49 q56 q50 (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (NSA.Obj.El q3)
                                                             (Tropic.X.NF.setup q5)) (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) q54 q47 q55
                                                           have q58 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q13 _ _ _ q52 q53) q57
                                                           have q59 := @Cash.Proof.azr (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q56
                                                           have q60 := @Cash.Proof.right1 (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q56 q50 q49 (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) q56 q47 q59
                                                           have q62 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q64 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                           have q79 := fun (q1 : ¬Scale.Mod G (hintCast atomRad)) => have q42 := (fun (q33 : ¬Tropic.Cmp q5 q15 q12 q13) => have q36 := (Tropic.X.D.small q5 false q12 false q13 q35
                                                             (Tropic.X.NF.atom q5 q13) q33 :); (Tropic.Step.cmp_z q5 (Scale.v G) q12 q8 q1 (Tropic.X.D.donePos _ _ _ _ q36 q40) :) :); have q43 := (Tropic.Mag.weak q5 q14 q17 q15 q12
                                                             (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) q13 (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.spot_intro q5 q14 5 q13 11 rfl rfl)
                                                             (Classical.byContradiction q42) (Tropic.Step.cmp_z q5 (Scale.v G) q12 q8 q1) q30 :); have q69 := (fun (q44 : ¬Tropic.Cmp q5 q15 q13 q6) =>
                                                             have q61 := (Tropic.X.D.small q5 true q13 true q6 q50 (Tropic.X.NF.atom q5 q6) q44 :); have q63 := (Tropic.X.D.plus _ _ _ _ _ _
                                                             (Tropic.X.D.negate q5 true q13 q50 q49 q61 q62) q58 q60 :); have q65 := (Tropic.X.D.doneNeg q5 true q13 q56 q35 q63 (Tropic.X.NF.atom q5 q13) q64 :);
                                                             have q66 := (Tropic.X.D.good q5 true q12 true q13 q35 (Tropic.X.NF.atom q5 q13) q65 :); have q67 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q66 q54) q40 q64 :);
                                                             have q68 := (Tropic.Step.sign_zero q5 q12 (Tropic.X.D.donePos q5 true q12 q35 q45 q40) q67 :); (Tropic.Step.cmp_z q5 (Scale.v G) q12 q8 q1 q68 :) :); have q74 := (fun
                                                             (q70 : Tropic.Good q5 false false q13) => have q71 := (Tropic.X.D.good q5 true q12 true q13 q35 (Tropic.X.NF.atom q5 q13) (Tropic.Step.of_zero q5 q13 true q70) :);
                                                             have q72 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q71 q54) q40 q64 :); have q73 := (Tropic.Step.sign_zero _ _
                                                             (Tropic.X.D.donePos q5 true q12 q35 q45 q40) q72 :); (Tropic.Step.cmp_z q5 (Scale.v G) q12 q8 q1 q73 :) :); have q75 := (Tropic.Mag.weak _ _ _ _ _ _
                                                             (Tropic.spot_intro q5 q14 5 q13 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 4 q6 11 rfl rfl) (Classical.byContradiction q69) q74 q30 :); have q76 := (Tropic.Mag.plus _ _ _ _ q32 _
                                                             (Tropic.Mag.plus _ _ _ _ q43 _ q75) :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q8 11 rfl rfl) _ _
                                                             (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) q1 q10 _ (Tropic.Mag.plus _ _ _ _ q26 _ q76) (@Tropic.checked q5 q14 _ 11 rfl (@Eq.refl Bool true)) :);
                                                             (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q22 q77) :)
                                                           exact Classical.byContradiction q79))
    work (by unfold work; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Ray.legal_val J_1) (Plot.app (Plot.app (Plot.app (Plot.app (legal_atom d J_1) (Transfer.Prog.plot_read
      ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
      ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) (Page ×ᵢ Bit ×ᵢ Ω)) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1)
      (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push
      ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty Page) (Bit ×ᵢ Ω)) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
      ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty Bit) (Page ×ᵢ Bit ×ᵢ Ω)) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))))) (Transfer.Prog.plot_read
      ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
      ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) Ω) J_1) (Transfer.Prog.plot_read
      ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
      (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Page) (Bit ×ᵢ Ω)) J_1) (Transfer.Prog.plot_read
      ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
      (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) (Page ×ᵢ Bit ×ᵢ Ω)) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
      (legal_ieval_const r J_1) (plot_id J_1))))))))))
               (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × Fin ρ.1.2) (fun ρ => Fin ρ.1.1.2) (fun ρ => if h : ρ.1.2 < ρ.1.1.2 then ⟨ρ.1.2, h⟩ else ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ =>
                 Fin ρ.1.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 506000000)) J_1) ‹Plot x_1›)
                 (legal_auto v J_1))))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) (room Ω pos).Ω) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Page) (Bit ×ᵢ (room Ω pos).Ω)) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) (Page ×ᵢ Bit ×ᵢ (room Ω pos).Ω)) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))))))) (fun t n => x.atom ..)
  refine ready x (fun b q s n =>
    ⟨fun y => X (ipair b (ipair q (ipair s y))) n,by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (l J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2)
                                                       (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push
                                                       ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Bit (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                       Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) (Page ×ᵢ Bit ×ᵢ Ω)) b) J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ =>
                                                       ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push
                                                       ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Page (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                       (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Page) (Bit ×ᵢ Ω)) q) J) (Transfer.Prog.plot_read
                                                       ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push
                                                       ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Bit (Transfer.Prog.push
                                                       ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                       (GermKit.U.standard Type) Transfer.Prog.empty Bit) Ω) s) J) ‹Plot x›))))))) (legal_auto n J)⟩)
    (by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Ray.legal_mk J_3) (plot_fun fun J_4 r_3 x_4 a => Plot.app (Plot.app (l J_4)
          (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)
          (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) (Page ×ᵢ Bit ×ᵢ Ω)) J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app
          (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ =>
          ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Page) (Bit ×ᵢ Ω)) J_4) (Plot.app
          (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Transfer.Prog.plot_read
          ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2)
          (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty Bit) Ω) J_4) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) ‹Plot x_4›))))))) (Plot.app
          (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (plot_proof fun i I => plot_fun fun J_4 r_3 x_4 a => Plot.app (Plot.app (l J_4) (Transfer.Prog.plot_read
      ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto
      (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Bit (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
      Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) (Page ×ᵢ Bit ×ᵢ Ω)) (x (ieval r (ieval r_1 (ieval r_2 i))))) J_4) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Page (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Page) (Bit ×ᵢ Ω)) (x_1 (ieval r_1 (ieval r_2 i)))) J_4) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Bit (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) Ω) (x_2 (ieval r_2 i))) J_4) ‹Plot x_4›))))))) (legal_auto (x_3 i) J_4))) ?_ ?_ ?_
  · intro b q s n
    exact Ray.ZBox.mono (fun _ => box ..) (by (set_option backward.isDefEq.respectTransparency false in
                                               let qq2 := hnatCast N * atomRad
                                               let qq4 := fixed ℝ
                                               have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let qq6 : Tropic.Kit := { K := NSA.Obj.El qq4, field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
                                               let qq7 := Tropic.Step.one qq6
                                               have qq9 := fun (qq3 : Tropic.Good qq6 false false qq7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true qq3)
                                               let qq10 := Q 506000000
                                               let qq11 := Q 507200000
                                               let qq12 := Q 507300000
                                               let qq13 : (Hy ℝ) := hintCast (hnatCast N)
                                               let qq14 := QN 507200000
                                               let qq15 : (Hy ℝ) := hintCast (hnatCast qq14)
                                               let qq16 := qq13 * hintCast atomRad
                                               let qq17 : (Hy ℝ) := hnatCast (QN 506000000)
                                               let qq18 : (Hy ℝ) := hnatCast qq14
                                               let qq19 : (Tropic.Basis qq6) := { base := 23, env := Tropic.fork qq6 4 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq7) fun h => qq10) (Tropic.fork qq6 2 (fun h =>
                                                                                    Tropic.Step.cost qq6 qq10) (Tropic.fork qq6 3 (fun h => qq11) fun h => Tropic.Step.cost qq6 qq11))) (Tropic.fork qq6 7 (Tropic.fork qq6 5 (fun h => qq12)
                                                 (Tropic.fork qq6 6 (fun h => qq13) fun h => qq15)) (Tropic.fork qq6 8 (fun h => qq16) (Tropic.fork qq6 9 (fun h => qq17) fun h => qq18))) }
                                               have qq20 := Tropic.spot_intro qq6 qq19 2 (Tropic.Step.cost qq6 qq10) 23 rfl rfl
                                               let qq21 := Tropic.Step.two qq6
                                               let qq22 := Tropic.Mag.join qq6 (Tropic.Mag.join qq6 qq21 qq10) qq11
                                               have qq23 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark qq6 qq22)
                                               have qq24 := Tropic.Mag.marked _ _ _ _ _ qq20 (Tropic.Mag.rightMark _ _ _ _ qq23)
                                               let qq26 := Tropic.Step.zero qq6
                                               have qq28 := fun (qq25 : Tropic.Good qq6 false false qq10) => @Iff.mp (0 < qq10) (¬Tropic.Good qq6 true true qq10) (Tropic.Op.ltNot qq6 qq26 qq10) (@And.left _ _ (@Q_large _))
                                                 (Tropic.Step.of_zero qq6 qq10 true qq25)
                                               have qq29 := Tropic.Mag.weak _ _ _ qq21 _ _ (Tropic.spot_intro qq6 qq19 1 qq10 23 rfl rfl) _ _ qq20 (Tropic.Step.cost_lb qq6 qq10) qq28 (Tropic.Mag.leftMark _ _ _ _ qq23)
                                               have qq30 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq6 _ _ _ (@Tropic.Mag.ofOne qq6 _ _ (@Tropic.spot_intro qq6 _ 0 qq7 23 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ qq24 _ qq29)
                                               have qq31 := @Iff.mp _ (¬Tropic.Cmp qq6 qq21 qq10 qq7) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                               have qq32 := Tropic.checked qq6 qq19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 23 1))))))) 23 rfl rfl
                                               have qq33 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq19 0 qq7 23 rfl rfl) _ _ (Tropic.spot_intro qq6 qq19 1 qq10 23 rfl rfl) qq31 qq9 _ qq30 qq32
                                               have qq34 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq6 qq19 0 qq7 23 rfl rfl)
                                               have qq35 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq6 qq19 4 _ 23 rfl rfl) (@Tropic.Mag.rightMark qq6 qq22 _ qq11 (Tropic.Mag.rootMark qq6 qq22))
                                               have qq36 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 507200000 rfl
                                               have qq37 := @Iff.mp _ (¬Tropic.Cmp qq6 qq10 qq11 qq7) (@Iff.refl _) (Q_gap qq36)
                                               have qq38 := Tropic.spot_intro qq6 qq19 4 (Tropic.Step.cost qq6 qq11) 23 rfl rfl
                                               have qq39 := Tropic.Mag.weak _ _ _ qq21 _ _ (Tropic.spot_intro qq6 qq19 3 qq11 23 rfl rfl) _ _ qq38 (Tropic.Step.cost_lb qq6 qq11) (Tropic.Step.cmp_z _ _ _ _ qq37)
                                                 (Tropic.Mag.leftMark _ _ _ _ qq23)
                                               have qq40 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq22 _ qq34) _ (Tropic.Mag.plus _ _ _ _ qq35 _ qq39)
                                               have qq41 := Tropic.checked qq6 qq19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 23 3))))))) 23 rfl rfl
                                               have qq42 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq19 0 qq7 23 rfl rfl) _ _ (Tropic.spot_intro qq6 qq19 3 qq11 23 rfl rfl) qq37 qq9 _ qq40 qq41
                                               let qq45 := @Cash.Proof.pre (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) qq10 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6))
                                               have qq46 := @Cash.Proof.cLeaf (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) qq45 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               let qq47 := @Cash.Proof.pre (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) qq17 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6))
                                               let qq48 := @Cash.Proof.leaf (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) (⟨1, 0, 0⟩) qq47
                                               have qq49 := @Cash.Proof.azr (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) qq48
                                               have qq50 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq6) _ _ _ _ _ qq46 qq49
                                               have qq51 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq6 qq17 qq10) (Tropic.X.NF.atom qq6 qq17) (Tropic.X.NF.atom qq6 qq10) qq50
                                               have qq52 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub qq6 qq17 qq10) (@QN_cast _))
                                               have qq54 := @Cash.Proof.cLeaf (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) qq47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have qq56 := @Cash.Proof.cLeaf (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) qq47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have qq57 := @Cash.Proof.azl (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) (@Cash.Proof.leaf (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) (⟨0, 1, 0⟩) qq45)
                                               have qq58 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq6) _ _ _ _ _ qq56 qq57
                                               have qq62 := fun (qq44 : ¬Tropic.Cmp qq6 qq21 qq10 qq17) => have qq53 := (Tropic.X.D.small qq6 true qq10 true qq17 qq48 (Tropic.X.NF.atom qq6 qq17) qq44 :);
                                                 have qq55 := (Tropic.X.D.negate qq6 true qq10 qq48 (@Cash.Proof.leaf (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) (⟨0, 1, 0⟩) qq47) qq53 qq54 :); have qq59 := (Tropic.X.D.plus _ _ _ _ _ _ qq55
                                                 (Tropic.X.D.good _ _ qq10 _ _ _ qq51 qq52) qq58 :); have qq60 := (Tropic.X.D.doneNeg _ _ _ _ _ qq59 (Tropic.X.NF.atom qq6 qq10) qq46 :);
                                                 (@Iff.mp (0 < qq10) (¬Tropic.Good qq6 true true qq10) (Tropic.Op.ltNot qq6 qq26 qq10) (@And.left _ _ (@Q_large _)) qq60 :)
                                               have qq63 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq62) qq28
                                               have qq66 := fun (qq64 : ¬Tropic.Good qq6 true false qq11) => @Iff.mp (0 < qq11) (¬Tropic.Good qq6 true true qq11) (Tropic.Op.ltNot qq6 qq26 qq11) (@And.left _ _ (@Q_large _))
                                                 (Tropic.Step.sign_cover _ _ qq64)
                                               let qq67 := Tropic.Op.mul qq6 qq17 qq11
                                               have qq68 := Tropic.Step.prod_sign qq6 qq17 qq11 qq67 (@Eq.refl (NSA.Obj.El qq4) qq67) false false (Cash.NSARules.nat_nonneg (QN 506000000)) (Classical.byContradiction qq66)
                                               have qq69 := Tropic.Op.aliasEq qq6 qq13 qq17 (Cash.NSARules.int_nat N)
                                               have qq70 := @Cash.Proof.epsL (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) qq47
                                               have qq71 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq70 (@Eq.refl Bool true)
                                               have qq72 := Tropic.X.NF.scale qq6 qq17 qq13 qq48 qq48 0 1 0 0 (@Eq.refl Bool true) qq69 (Tropic.X.NF.atom qq6 qq17) qq71
                                               have qq77 := fun (qq43 : Tropic.Good qq6 false false qq13) => have qq73 := (Tropic.X.D.good qq6 true qq17 true qq13 qq48 qq72 (Tropic.Step.of_zero qq6 qq13 true qq43) :);
                                                 have qq74 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ qq73 qq54) (Tropic.X.NF.atom qq6 qq17) qq56 :); have qq75 := (Tropic.Step.prod_sign _ _ _ qq67 rfl _ _ qq74
                                                 (Classical.byContradiction qq66) :); (Tropic.Step.prod_nz _ qq17 qq11 _ (@Eq.refl (NSA.Obj.El qq4) qq67) qq63 (Tropic.Step.cmp_z _ _ _ _ qq37) (Tropic.Step.sign_zero _ _ qq68 qq75) :)
                                               let qq80 := @Cash.Proof.pre (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) qq11 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6))
                                               have qq81 := @Cash.Proof.cLeaf (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) qq80 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               let qq82 := @Cash.Proof.pre (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) qq18 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6))
                                               let qq83 := @Cash.Proof.leaf (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) (⟨1, 0, 0⟩) qq82
                                               have qq84 := @Cash.Proof.azr (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) qq83
                                               have qq85 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq6) _ _ _ _ _ qq81 qq84
                                               have qq86 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq6 qq18 qq11) (Tropic.X.NF.atom qq6 qq18) (Tropic.X.NF.atom qq6 qq11) qq85
                                               have qq87 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub qq6 qq18 qq11) (@QN_cast _))
                                               have qq89 := @Cash.Proof.cLeaf (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) qq82 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have qq91 := @Cash.Proof.cLeaf (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) qq82 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have qq92 := @Cash.Proof.azl (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) (@Cash.Proof.leaf (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) (⟨0, 1, 0⟩) qq80)
                                               have qq93 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq6) _ _ _ _ _ qq91 qq92
                                               have qq97 := fun (qq79 : ¬Tropic.Cmp qq6 qq21 qq11 qq18) => have qq88 := (Tropic.X.D.small qq6 true qq11 true qq18 qq83 (Tropic.X.NF.atom qq6 qq18) qq79 :);
                                                 have qq90 := (Tropic.X.D.negate qq6 true qq11 qq83 (@Cash.Proof.leaf (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) (⟨0, 1, 0⟩) qq82) qq88 qq89 :); have qq94 := (Tropic.X.D.plus _ _ _ _ _ _ qq90
                                                 (Tropic.X.D.good _ _ qq11 _ _ _ qq86 qq87) qq93 :); have qq95 := (Tropic.X.D.doneNeg _ _ _ _ _ qq94 (Tropic.X.NF.atom qq6 qq11) qq81 :);
                                                 (@Iff.mp (0 < qq11) (¬Tropic.Good qq6 true true qq11) (Tropic.Op.ltNot qq6 qq26 qq11) (@And.left _ _ (@Q_large _)) qq95 :)
                                               have qq98 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq97) (Tropic.Step.cmp_z _ _ _ _ qq37)
                                               have qq101 := fun (qq99 : ¬Tropic.Good qq6 true false qq10) => @Iff.mp (0 < qq10) (¬Tropic.Good qq6 true true qq10) (Tropic.Op.ltNot qq6 qq26 qq10) (@And.left _ _ (@Q_large _))
                                                 (Tropic.Step.sign_cover _ _ qq99)
                                               let qq102 := Tropic.Op.mul qq6 qq18 qq10
                                               have qq103 := Tropic.Step.prod_sign qq6 qq18 qq10 qq102 (@Eq.refl (NSA.Obj.El qq4) qq102) false false (Cash.NSARules.nat_nonneg qq14) (Classical.byContradiction qq101)
                                               have qq104 := Tropic.Op.aliasEq qq6 qq15 qq18 (Cash.NSARules.int_nat qq14)
                                               have qq105 := @Cash.Proof.epsL (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) qq82
                                               have qq106 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq105 (@Eq.refl Bool true)
                                               have qq107 := Tropic.X.NF.scale qq6 qq18 qq15 qq83 qq83 0 1 0 0 (@Eq.refl Bool true) qq104 (Tropic.X.NF.atom qq6 qq18) qq106
                                               have qq112 := fun (qq78 : Tropic.Good qq6 false false qq15) => have qq108 := (Tropic.X.D.good qq6 true qq18 true qq15 qq83 qq107 (Tropic.Step.of_zero qq6 qq15 true qq78) :);
                                                 have qq109 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ qq108 qq89) (Tropic.X.NF.atom qq6 qq18) qq91 :); have qq110 := (Tropic.Step.prod_sign _ _ _ qq102 rfl _ _ qq109
                                                 (Classical.byContradiction qq101) :); (Tropic.Step.prod_nz qq6 qq18 qq10 qq102 (@Eq.refl (NSA.Obj.El qq4) qq102) qq98 qq28 (Tropic.Step.sign_zero _ _ qq103 qq110) :)
                                               have qq113 := Tropic.Step.prod_nz qq6 qq13 qq15 qq16 rfl qq77 qq112
                                               have qq114 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq6 qq19 6 qq13 23 rfl rfl) _ _ (Tropic.spot_intro qq6 qq19 7 qq15 23 rfl rfl) _ _ (Tropic.spot_intro qq6 qq19 8 qq16 23 rfl rfl)
                                                 (@Eq.refl (NSA.Obj.El qq4) qq16) qq113
                                               have qq115 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq22 _ qq34) _ (Tropic.Mag.ofUnit _ _ qq22 _ qq114)
                                               have qq116 := Tropic.Mag.plus _ _ _ _ qq115 _ (@Tropic.Mag.plus qq6 qq19 qq22 _ qq24 _ (@Tropic.Mag.plus qq6 qq19 qq22 _ qq29 _ qq35))
                                               have qq124 := fun (qq117 : ¬Tropic.Cmp qq6 qq21 qq13 qq17) => have qq118 := (Tropic.X.D.small qq6 false qq13 false qq17 qq48 (Tropic.X.NF.atom qq6 qq17) qq117 :);
                                                 have qq119 := (Tropic.Step.of_zero qq6 qq13 true (Tropic.X.D.donePos _ _ _ _ qq118 qq72) :); have qq120 := (Tropic.X.D.good qq6 true qq17 true qq13 qq48 qq72 qq119 :);
                                                 have qq121 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ qq120 qq54) (Tropic.X.NF.atom qq6 qq17) qq56 :); have qq122 := (Tropic.Step.prod_sign _ _ _ qq67 rfl _ _ qq121
                                                 (Classical.byContradiction qq66) :); (Tropic.Step.prod_nz _ qq17 qq11 _ (@Eq.refl (NSA.Obj.El qq4) qq67) qq63 (Tropic.Step.cmp_z _ _ _ _ qq37) (Tropic.Step.sign_zero _ _ qq68 qq122) :)
                                               have qq125 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq19 6 qq13 23 rfl rfl) _ _ (Tropic.spot_intro qq6 qq19 9 qq17 23 rfl rfl) (Classical.byContradiction qq124) qq77
                                                 (Tropic.Mag.leftMark _ _ _ _ qq23)
                                               have qq133 := fun (qq126 : ¬Tropic.Cmp qq6 qq21 qq15 qq18) => have qq127 := (Tropic.X.D.small qq6 false qq15 false qq18 qq83 (Tropic.X.NF.atom qq6 qq18) qq126 :);
                                                 have qq128 := (Tropic.Step.of_zero qq6 qq15 true (Tropic.X.D.donePos _ _ _ _ qq127 qq107) :); have qq129 := (Tropic.X.D.good qq6 true qq18 true qq15 qq83 qq107 qq128 :);
                                                 have qq130 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ qq129 qq89) (Tropic.X.NF.atom qq6 qq18) qq91 :); have qq131 := (Tropic.Step.prod_sign _ _ _ qq102 rfl _ _ qq130
                                                 (Classical.byContradiction qq101) :); (Tropic.Step.prod_nz qq6 qq18 qq10 qq102 (@Eq.refl (NSA.Obj.El qq4) qq102) qq98 qq28 (Tropic.Step.sign_zero _ _ qq103 qq131) :)
                                               have qq134 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq19 7 qq15 23 rfl rfl) _ _ (Tropic.spot_intro qq6 qq19 10 qq18 23 rfl rfl) (Classical.byContradiction qq133) qq112
                                                 (Tropic.Mag.leftMark _ _ _ _ qq23)
                                               have qq135 := Tropic.Mag.plus _ _ _ _ qq39 _ (Tropic.Mag.plus _ _ _ _ qq125 _ qq134)
                                               have qq137 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq6) qq17 _ _ _ 1 qq105
                                               have qq138 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq137 (@Eq.refl Bool true)
                                               let qq139 := @Cash.Proof.pre (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) qq17 (nat_lit 1) qq82
                                               let qq140 := @Cash.Proof.leaf (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) (⟨1, 0, 0⟩) qq139
                                               have qq141 := Tropic.X.NF.mul qq6 qq13 qq15 qq16 qq48 qq83 qq140 (@Eq.refl (NSA.Obj.El qq4) qq16) qq72 qq107 qq138
                                               have qq143 := @Cash.Proof.cLeaf (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) qq139 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               let qq145 : (Hy ℝ) := hintCast qq2
                                               let qq146 : (Hy ℝ) := hintCast (hnatCast (QN 507300000))
                                               have qq147 := Tropic.Op.aliasEq qq6 qq145 qq16 (Cash.NSARules.int_mul (hnatCast N) atomRad)
                                               have qq148 := @Cash.Proof.epsL (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) qq139
                                               have qq149 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq148 (@Eq.refl Bool true)
                                               have qq150 := Tropic.X.NF.scale qq6 qq16 qq145 qq140 qq140 0 1 0 0 (@Eq.refl Bool true) qq147 qq141 qq149
                                               let qq151 : (Hy ℝ) := hnatCast (QN 507300000)
                                               have qq152 := Tropic.Op.aliasEq qq6 qq146 qq151 (Cash.NSARules.int_nat (QN 507300000))
                                               let qq153 := @Cash.Proof.pre (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) qq151 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6))
                                               have qq154 := @Cash.Proof.epsL (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) qq153
                                               have qq155 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq154 (@Eq.refl Bool true)
                                               let qq156 := @Cash.Proof.leaf (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) (⟨1, 0, 0⟩) qq153
                                               have qq157 := Tropic.X.NF.scale qq6 qq151 qq146 qq156 qq156 0 1 0 0 (@Eq.refl Bool true) qq152 (Tropic.X.NF.atom qq6 qq151) qq155
                                               have qq158 := @Cash.Proof.cLeaf (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) qq153 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have qq159 := @Cash.Proof.azl (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) qq140
                                               have qq160 := @Cash.Proof.left0 (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) (@Cash.Proof.leaf (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) (⟨0, 1, 0⟩) qq153) qq140 qq156 (@Cash.Proof.z
                                                 (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6)) qq140 qq158 qq159
                                               have qq161 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq6 qq145 qq146) qq150 qq157 qq160
                                               have qq166 := @Cash.Proof.cLeaf (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) (@Cash.Proof.pre (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) qq12 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El qq4)
                                                 (Tropic.X.NF.setup qq6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have qq167 := @Cash.Proof.azr (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) qq156
                                               let qq168 := @Cash.Proof.leaf (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) qq12 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El qq4)
                                                 (Tropic.X.NF.setup qq6)))
                                               have qq169 := @Cash.Proof.left1 (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) qq156 qq168 (@Cash.Proof.leaf (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El qq4)
                                                 (Tropic.X.NF.setup qq6) qq12 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6)))) (@Cash.Proof.z (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6)) qq156 qq166 qq167
                                               have qq170 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq6 qq151 qq12) (Tropic.X.NF.atom qq6 qq151) (Tropic.X.NF.atom qq6 qq12) qq169
                                               have qq171 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub qq6 qq151 qq12) (@QN_cast _))
                                               have qq172 := @Cash.Proof.aj (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) qq168 qq140
                                               have qq173 := @Cash.Proof.azl (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) qq168
                                               have qq174 := @Cash.Proof.right0 (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) qq156 qq168 (@Cash.Proof.leaf (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) (⟨0, 1, 0⟩) qq153) (@Cash.Proof.z
                                                 (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6)) qq168 qq158 qq173
                                               have qq175 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq6) _ _ _ _ _ qq174 qq172
                                               have qq177 := @Cash.Proof.cLeaf (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) qq139 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have qq178 := @Cash.Proof.azr (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) qq168
                                               have qq179 := @Cash.Proof.right1 (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) qq168 qq140 (@Cash.Proof.leaf (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) (⟨0, 1, 0⟩) qq139) (@Cash.Proof.z
                                                 (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6)) qq168 qq177 qq178
                                               have qq183 := @Nat.le_of_ble_eq_true (Nat.succ 507200000) 507300000 rfl
                                               have qq184 := @Iff.mp _ (¬Tropic.Cmp qq6 qq11 qq12 qq7) (@Iff.refl _) (Q_gap qq183)
                                               have qq187 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub qq6 qq18 qq11) (@QN_cast _))
                                               have qq188 := @Cash.Proof.azl (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) (@Cash.Proof.z (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6))
                                               have qq189 := @Cash.Proof.both _ (Tropic.X.NF.setup qq6) _ _ _ _ _ _ _ qq89 qq81 qq188
                                               have qq190 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ qq18 _ _ _ qq86 qq187) qq189
                                               have qq191 := @Cash.Proof.cLeaf (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) qq80 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have qq193 := @Cash.Proof.azr (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) (@Cash.Proof.leaf (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) (⟨0, 1, 0⟩) qq82)
                                               have qq194 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq6) _ _ _ _ _ qq81 qq193
                                               have qq199 := fun (qq186 : ¬Tropic.Cmp qq6 qq21 qq18 qq11) => have qq192 := (Tropic.X.D.small qq6 true qq18 true qq11 (@Cash.Proof.leaf (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6)
                                                 (⟨1, 0, 0⟩) qq80) (Tropic.X.NF.atom qq6 qq11) qq186 :); have qq195 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ qq192 qq191) qq190 qq194 :);
                                                 have qq196 := (Tropic.X.D.doneNeg _ _ _ _ _ qq195 (Tropic.X.NF.atom qq6 qq18) qq91 :); have qq197 := (Tropic.Step.prod_sign _ _ _ qq102 rfl _ _ qq196 (Classical.byContradiction qq101) :);
                                                 (Tropic.Step.prod_nz qq6 qq18 qq10 qq102 (@Eq.refl (NSA.Obj.El qq4) qq102) qq98 qq28 (Tropic.Step.sign_zero _ _ qq103 qq197) :)
                                               have qq200 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq19 10 qq18 23 rfl rfl) _ _ (Tropic.spot_intro qq6 qq19 3 qq11 23 rfl rfl) (Classical.byContradiction qq199) qq98
                                                 (Tropic.Mag.leftMark _ _ _ _ qq23)
                                               have qq202 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub qq6 qq17 qq10) (@QN_cast _))
                                               have qq203 := @Cash.Proof.both _ (Tropic.X.NF.setup qq6) _ _ _ _ _ _ _ qq54 qq46 qq188
                                               have qq204 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ qq17 _ _ _ qq51 qq202) qq203
                                               have qq205 := @Cash.Proof.cLeaf (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) qq45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have qq207 := @Cash.Proof.azr (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) (@Cash.Proof.leaf (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) (⟨0, 1, 0⟩) qq47)
                                               have qq208 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq6) _ _ _ _ _ qq46 qq207
                                               have qq213 := fun (qq201 : ¬Tropic.Cmp qq6 qq21 qq17 qq10) => have qq206 := (Tropic.X.D.small qq6 true qq17 true qq10 (@Cash.Proof.leaf (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6)
                                                 (⟨1, 0, 0⟩) qq45) (Tropic.X.NF.atom qq6 qq10) qq201 :); have qq209 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ qq206 qq205) qq204 qq208 :);
                                                 have qq210 := (Tropic.X.D.doneNeg _ _ _ _ _ qq209 (Tropic.X.NF.atom qq6 qq17) qq56 :); have qq211 := (Tropic.Step.prod_sign _ _ _ qq67 rfl _ _ qq210 (Classical.byContradiction qq66) :);
                                                 (Tropic.Step.prod_nz _ qq17 qq11 _ (@Eq.refl (NSA.Obj.El qq4) qq67) qq63 (Tropic.Step.cmp_z _ _ _ _ qq37) (Tropic.Step.sign_zero _ _ qq68 qq211) :)
                                               have qq214 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq19 9 qq17 23 rfl rfl) _ _ (Tropic.spot_intro qq6 qq19 1 qq10 23 rfl rfl) (Classical.byContradiction qq213) qq63
                                                 (Tropic.Mag.leftMark _ _ _ _ qq23)
                                               have qq217 := Tropic.checked qq6 qq19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 7)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))))))) 23 rfl rfl
                                               have qq220 := fun (qq1 : ¬qq2 ≤ pathRad) => have qq164 := (fun (qq162 : ¬Tropic.Good qq6 true false (Tropic.Op.sub qq6 qq145 qq146)) => qq1 (@Iff.mpr _ _ (@Tropic.X.Map.weak qq6 _ _ qq2 _)
                                                 (@Tropic.Step.sign_cover qq6 _ qq162)) :); have qq165 := (Tropic.X.D.good _ _ qq12 _ _ _ qq161 (Classical.byContradiction qq164) :); have qq176 := (Tropic.X.D.plus _ _ _ _ _ _ qq165
                                                 (Tropic.X.D.good _ _ qq12 _ _ _ qq170 qq171) qq175 :); have qq182 := (fun (qq136 : ¬Tropic.Cmp qq6 qq21 qq12 qq16) =>
                                                 have qq142 := (Tropic.X.D.small qq6 true qq12 true qq16 qq140 qq141 qq136 :); have qq144 := (Tropic.X.D.negate qq6 true qq12 qq140 (@Cash.Proof.leaf (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6)
                                                 (⟨0, 1, 0⟩) qq139) qq142 qq143 :); have qq180 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ qq144 qq176 qq179) (Tropic.X.NF.atom qq6 qq12) qq166 :); (@Iff.mp (0 < qq12)
                                                 (¬Tropic.Good qq6 true true qq12) (Tropic.Op.ltNot qq6 qq26 qq12) (@And.left _ _ (@Q_large _)) qq180 :) :); have qq185 := (Tropic.Mag.weak _ _ _ _ _ _
                                                 (Tropic.spot_intro qq6 qq19 5 qq12 23 rfl rfl) _ _ (Tropic.spot_intro qq6 qq19 8 qq16 23 rfl rfl) (Classical.byContradiction qq182) (Tropic.Step.cmp_z _ _ _ _ qq184)
                                                 (Tropic.Mag.leftMark _ _ _ _ qq23) :); have qq215 := (Tropic.Mag.plus _ _ _ _ qq185 _ (Tropic.Mag.plus _ _ _ _ qq200 _ qq214) :); have qq216 := (Tropic.Mag.plus _ _ _ _ qq116 _
                                                 (Tropic.Mag.plus _ _ _ _ qq135 _ qq215) :); have qq218 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq19 0 qq7 23 rfl rfl) _ _
                                                 (Tropic.spot_intro qq6 qq19 5 qq12 23 rfl rfl) qq184 qq9 _ qq216 qq217 :); have qq219 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq33 qq42) qq218 :);
                                                 (Tropic.Mag.finish _ _ qq219 :)
                                               exact Classical.byContradiction qq220))
  · intros; ext1; funext; exact zero _
  · intro b q s i; ext1; funext y
    have : back v (hval i) = i := by (suffices qqq0 : ∀ (capture : ℕ) (i capture_1 : Fin capture), (if h : i.val < capture then ⟨i.val, h⟩ else capture_1) = i from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         have qq30 := fun (qq10 : ShelfModel.Stage) => have qq28 := (fun (qq11 : ShelfModel.Sample → ℕ) (qq12 : Rep qq10 (QN 506000000) qq11) => have qq26 := (fun (qq13 : ShelfModel.Sample → ℕ)
                                           (qq14 : Rep qq10 (hval i) qq13) => have qq24 := (fun (qq15 : Reidx qq10) (qq16 : (i : ShelfModel.Sample) → Fin (qq11 (qq15.run i))) (qq17 : Rep qq15.stage v qq16) =>
                                           have qq18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 506000000) _ (fun i => qq11 (qq15.run i)) (@Transfer.Prog.models_empty qq15.stage) (Rep.reidx qq12 qq15) :);
                                           have qq19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => qq13 (qq15.run i)) qq18 (Rep.reidx qq14 qq15) :); have qq20 := (Transfer.Prog.models_push _ (fun ρ =>
                                           Fin ρ.1.2) Bank _ v _ qq16 qq19 qq17 :); have qq21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => qq11 (qq15.run i)) (@Transfer.Prog.models_empty qq15.stage)
                                           (Rep.reidx qq12 qq15) :); have qq22 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq21 :); have qq23 := (@Transfer.Prog.fits qq15.stage ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × Fin ρ.1.2)
                                           (fun ρ => Fin ρ.1.1.2) (fun ρ => if h : ρ.1.2 < ρ.1.1.2 then ⟨ρ.1.2, h⟩ else ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2) Bank (Transfer.Prog.push
                                           ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 506000000)) (hval i)) v) Bank (fun i => ⟨⟨⟨PUnit.unit, qq11
                                           (qq15.run i)⟩, qq13 (qq15.run i)⟩, qq16 i⟩) qq20 qq22 :); (Transfer.doneBase qq15.stage _ qq23 :) :); (Transfer.discharge _ _ Bank _ _ (@Transfer.Prog.rep_readType qq10 _ _ _ _
                                           (@Transfer.Prog.models_push qq10 (PUnit.{1}) _ _ _ _ _ qq11 (@Transfer.Prog.models_empty qq10) qq12)) qq24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq10 Type ℕ) qq26 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq10 Type ℕ) qq28 :)
                                         have qq47 := fun (qq1 : ShelfModel.Stage) => have qq45 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 (QN 506000000) qq2) => have qq43 := (fun (qq4 : Reidx qq1)
                                           (qq5 : (i : ShelfModel.Sample) → Fin (qq2 (qq4.run i))) (qq6 : Rep qq4.stage i qq5) => have qq41 := (fun (qq7 : Reidx qq4.stage) (qq8 : (i : ShelfModel.Sample) → Fin (qq2 (qq4.run (qq7.run i))))
                                           (qq9 : Rep qq7.stage (I := Bank) (α := fun (i : ShelfModel.Sample) => Fin (qq2 (qq4.run (qq7.run i)))) Classical.ofNonempty qq8) => have qq31 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                           (fixed ℕ) _ (QN 506000000) _ (fun i => qq2 (qq4.run (qq7.run i))) (@Transfer.Prog.models_empty qq7.stage) (Rep.reidx (Rep.reidx qq3 qq4) qq7) :); have qq32 := (Transfer.Prog.rep_read _ _ _ _ _
                                           (@hval._proof_1 N i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq7.stage) (Rep.reidx (Rep.reidx qq3 qq4) qq7))
                                           (@Rep.reidx _ _ _ i qq5 qq6 qq7)) :); have qq33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (qq5 (qq7.run i)).val) qq31 qq32 :);
                                           have qq34 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2) Bank _ v _ qq8 qq33 qq9 :); have qq35 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq30) _ qq34 :);
                                           have qq36 := (Transfer.tr_eq _ _ (back v (hval i)) _ _ _ qq35 (Rep.reidx qq6 qq7) :); have qq39 := (fun (qq37 : ShelfModel.Sample) => qqq0 (qq2 (qq4.run (qq7.run qq37))) (qq5 (qq7.run qq37))
                                           (qq8 qq37) :); (Transfer.doneBase qq7.stage _ (Transfer.finish _ _ qq36 qq39) :) :); (Transfer.discharge _ _ Bank _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                           (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx qq1 _ _ _ qq2 qq3 qq4))) qq41 :) :); (Transfer.discharge _ _ (HFin N) _ _ (@Transfer.Prog.rep_readType qq1 _ _ _ _
                                           (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ _ _ qq2 (@Transfer.Prog.models_empty qq1) qq3)) qq43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq45 :)
                                         exact Transfer.doneClose _ _ qq47); clear i; intro capture i capture); simp [i.isLt]
    dsimp [_root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.eval_mk, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.pull_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.bit_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.cut_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.eval_mk, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.scale_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.zero_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.inf_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.const_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.sup_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.top_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.bot_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.inf_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.sup_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.add_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.pull_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.bend_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.shift_val]
    rw [step _ _ (by (suffices qqq0 : ∀ (capture : ℕ) (i : Fin capture), i.val < capture from (by
                         set_option backward.isDefEq.respectTransparency false in
                         have qq20 := fun (qq1 : ShelfModel.Stage) => have qq18 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 (QN 506000000) qq2) => have qq16 := (fun (qq4 : Reidx qq1) (qq5 : (i : ShelfModel.Sample) → Fin (qq2
                           (qq4.run i))) (qq6 : Rep qq4.stage i qq5) => have qq7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => qq2 (qq4.run i)) (@Transfer.Prog.models_empty qq4.stage) (Rep.reidx qq3 qq4) :);
                           have qq8 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin N) _ i _ qq5 qq7 qq6 :); have qq9 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 N i) _ qq8 :); have qq10 := (Transfer.Prog.models_push _
                           (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (qq5 i).val) (@Transfer.Prog.models_empty qq4.stage) qq9 :); have qq11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => qq2 (qq4.run i)) qq10
                           (Rep.reidx qq3 qq4) :); have qq12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ qq11 :); have qq14 := (fun (qq13 : ShelfModel.Sample) => qqq0 (qq2 (qq4.run qq13)) (qq5 qq13) :);
                           (Transfer.doneBase qq4.stage _ (Transfer.finish _ _ qq12 qq14) :) :); (Transfer.discharge _ _ (HFin N) _ _ (@Transfer.Prog.rep_readType qq1 _ _ _ _ (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ _ _ qq2
                           (@Transfer.Prog.models_empty qq1) qq3)) qq16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq18 :)
                         exact Transfer.doneClose _ _ qq20); clear i this; intro capture i); omega)]
    simp [work,this]
    rw [show isnd (isnd (isnd (ipair b (ipair q (ipair s y))))) = y by simp]

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
