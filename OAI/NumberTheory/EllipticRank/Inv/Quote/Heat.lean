-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.Quote.Window

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Seal
variable {s : Seal W B} {x : State W}

open scoped BigOperators Classical

namespace Near

variable (n : s.Near x) (r : Ray B)

/-- Draw smoothing backgrounds at hot places. -/
abbrev Dice := ∀ v, (n.window r (some v)).Spin

/-- Their warm-up blocks. -/
def ws (t : n.Dice r) : Warm P :=
  fun v => s.heat ((n.window r (some v)).back (t v))

/-- Heated quote: use a window at each hot place independently. -/
def hot : P.Table := 𝔼 t, s.pre x (n.ws r t)

theorem hot_pre : s.Pre x (n.hot r) :=
  expect_mem (s := {p | s.Pre x p}) pre_convex (fun t => n.pre (fun v =>
    n.heat (((n.window r (some v)).back_bound (t v)).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                                let q2 := Scale.T P.s
                                                                let q3 := q2 ^ 60
                                                                let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                have q5 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                                                let q6 : ℝ := Nat.cast q2
                                                                have q7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 1 1 q5) rfl
                                                                have q8 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q7
                                                                have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 2 2 q5) rfl
                                                                have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 4 4 q5) rfl
                                                                have q11 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q8 q9) q10
                                                                have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 8 8 q5) rfl
                                                                have q13 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q11 q12
                                                                have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 16 1 q5) rfl
                                                                have q15 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q13 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q6) q14
                                                                have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 17 17 q5) rfl
                                                                have q17 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q15 q16
                                                                have q18 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q4 q2 34) q17
                                                                have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 3 3 q5) rfl
                                                                have q20 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powSucc ℝ _ q6 2 _ _ _ q8 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q6)
                                                                  (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q6 _ _ _ 2 1 q5) rfl)) q19
                                                                have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 6 1 q5) rfl
                                                                have q22 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q20 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q6) q21
                                                                have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 7 7 q5) rfl
                                                                have q24 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q22 q23
                                                                have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 14 1 q5) rfl
                                                                have q26 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q24 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q6) q25
                                                                have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 15 15 q5) rfl
                                                                have q28 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q26 q27
                                                                have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 30 30 q5) rfl
                                                                have q30 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q28 q29
                                                                have q31 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q4 q2 60) q30
                                                                have q32 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q31 (@RankCircuits.Cash.Proof.normOne ℝ q4) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                have q33 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                let q34 := RankCircuits.Cash.Proof.pre q6 60 RankCircuits.Cash.Proof.eps
                                                                have q35 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q36 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                                                                have q37 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q33 q35 q36
                                                                have q38 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q3) RankCircuits.Cash.Proof.eps) _ _ q32 q37
                                                                have q39 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q18 q38 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                have q41 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                                have q42 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q41
                                                                have q43 := Grains.Proof.lower _ _ _ q42 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                                have q44 := Grains.Proof.lower _ _ _ q43 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                have q45 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                have q46 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                have q47 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q44 q45) (Grains.Proof.head _ _ _ _ q46)
                                                                have q48 := Grains.Proof.step _ _ _ q47 (@Grains.Proof.head _ q6 1000000 _ (@Grains.Proof.tail _ _ 64 _ q46)) 34 60 _ 26 _ _ (Grains.Proof.nil q6) rfl
                                                                let q49 := RankCircuits.Cash.Proof.pre q6 34 RankCircuits.Cash.Proof.eps
                                                                have q50 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q44 q45) (Grains.Proof.head _ _ _ _ q46) 0 0 _ 26000000 q49 q34 q48 rfl
                                                                have q51 := Grains.Proof.step _ _ _ q44 q45 0 0 _ 1664000000 q49 q34 q50 rfl
                                                                have q52 := Grains.Proof.step _ _ _ q43 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                  (Scale.grain P.s))))) 0 0 _ 53248000000 q49 q34 q51 rfl
                                                                have q53 := Grains.Proof.step _ _ _ q42 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                  (Scale.grain P.s)))) 0 0 _ 1703936000000 q49 q34 q52 rfl
                                                                have q54 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _
                                                                  (@Scale.grain _))) 0 0 _ 1703936000000 q49 q34 q53 rfl
                                                                let q55 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q34
                                                                have q56 := Grains.Proof.repay 1000000 1703936000000 13 q49 q34 (RankCircuits.Cash.Proof.node q55 (RankCircuits.Cash.Proof.leaf
                                                                  ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q49)) (Grains.Proof.b_one 1000000 rfl) q54 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                have q57 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                                have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                  (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q34) rfl
                                                                have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                                  (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q49) rfl
                                                                let q60 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q49
                                                                have q61 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q34) q60
                                                                have q62 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q58 q59 q61
                                                                have q63 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q56 q57 q62
                                                                have q64 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                                                have q65 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q63 q64 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q60 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                  (@RankCircuits.Cash.Proof.aj ℝ _ _ q60))
                                                                have q66 := Grains.Proof.lower _ _ _ q47 (@Grains.Proof.head _ q6 1000000 _ (@Grains.Proof.tail _ _ 64 _ q46))
                                                                have q67 := Grains.Proof.pre_pos _ 60 _ q66 Grains.Proof.eps_pos
                                                                have q68 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q67 rfl
                                                                have q69 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q55
                                                                have q70 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q34 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                  (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                  (⟨1, 0, 0⟩) rfl
                                                                have q71 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q55) q60
                                                                have q72 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q70 q69) q71
                                                                have q73 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q65 q68 q72
                                                                have q75 := fun (q1 : (¬q2 ^ 34 ≤ q3 :)) => have q40 := (@RankCircuits.Cash.Proof.sendGap ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) q3 (q2 ^ 34 :) rfl
                                                                  (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q74 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _
                                                                  (RankCircuits.Cash.Proof.certify _ _ _ _ q39 q40) q73 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q60 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q55 _ _ _
                                                                  (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q34 _ _ rfl) q36) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q49 _ _ rfl) q36) :);
                                                                  (RankCircuits.Cash.Proof.hfalse q74 :)
                                                                exact Classical.byContradiction q75)))))

/-- For Small blocks presenting atom bags, get the smoothing marginal (hot place). -/
theorem hot_marg {v} (hv : v ≠ none)
    (b : Multiset (B.Gen v)) {A : P.Question v}
    (h : Book.pile b = A.pile) (g : B.Small A.slots) :
    (n.hot r).cost v A = (n.window r v).marg b := by
  obtain _|v := v; · contradiction
  simp only [Db.cost,hot,Finset.expect_apply,Window.marg]
  refine Eq.trans ?_ (expect_coord (X := fun u => (n.window r (some u)).Spin) v (fun _ => _))
  refine Finset.expect_congr rfl (fun t _ => (s.pre_cost x (n.ws r t) _ A g).trans ?_)
  exact congrArg (· - _) (s.fare_add x ((n.window r (some v)).back (t v)) h).symm

theorem hot_gen {v} (hv : v ≠ none) (i : B.Gen v) :
    (n.hot r).cost v i.val = (n.window r v).marg {i} :=
  n.hot_marg r hv _ (Book.pile_singleton i) (B.atom i.property).toSmall

theorem hot_total {v} (hv : v ≠ none) (l : SlotList (B.Gen v)) :
    l.total (fun i => (n.hot r).cost v i.val) =
      (l.bag.map fun i => (n.window r v).marg {i}).sum :=
  (SlotList.total_congr (g := fun i => (n.window r v).marg {i})
    (fun _ => n.hot_gen r hv _)).trans (l.total_bag _)

/-- Hot near-additivity on short lists with small juxtaposition. -/
theorem hot_add {v} (hv : v ≠ none) (l : SlotList (B.Gen v))
    (size : l.size ≤ 2 * P.s.T)
    (sm : B.Small (Block.pi fun i => (l.slot i).val).slots) :
    |(n.hot r).cost v (Block.pi fun i => (l.slot i).val) -
      l.total (fun i => (n.hot r).cost v i.val)| ≤ (P.s.M : ℝ)⁻¹ := by
  rw [n.hot_marg r hv _ (Book.pile_bag l) sm,n.hot_total r hv]
  exact ((n.window r v).additive (l.card_bag.trans_le size)).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                        let q3 : ℝ := Nat.cast (Scale.T P.s)
                                                                        let q4 := q3 ^ 3
                                                                        let q5 : ℝ := Nat.cast P.s.M
                                                                        let q6 := q5⁻¹
                                                                        let q7 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                        let q8 := RankCircuits.Cash.Proof.pre q4⁻¹ 1 RankCircuits.Cash.Proof.eps
                                                                        have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q7 q8) (@Eq.refl Bool true)
                                                                        have q10 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q7 2) (@RankCircuits.Cash.Proof.normAtom ℝ q7 (q4⁻¹)) q9
                                                                        have q11 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q7 2 q4) q10
                                                                        let q12 := RankCircuits.Cash.Proof.pre q6 1 RankCircuits.Cash.Proof.eps
                                                                        have q13 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                        have q14 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q6) q13
                                                                        have q15 := @RankCircuits.Cash.Proof.ajs ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q8) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
                                                                        have q16 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q11 q14 q15
                                                                        have q18 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                                        have q19 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q18
                                                                        have q20 := Grains.Proof.lower _ _ _ q19 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                                        have q21 := Grains.Proof.lower _ _ _ q20 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                          (Scale.grain P.s)))))
                                                                        have q22 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                          (Scale.grain P.s)))))
                                                                        have q23 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                          (Scale.grain P.s)))))
                                                                        have q24 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q21 q22) (Grains.Proof.head _ _ _ _ q23)
                                                                        have q25 := Grains.Proof.lower _ _ _ q24 (@Grains.Proof.head q5 q3 1000000 _ (@Grains.Proof.tail _ q5 64 _ q23))
                                                                        have q26 := Grains.Proof.pre_pos _ 3 _ q25 Grains.Proof.eps_pos
                                                                        have q27 := RankCircuits.Cash.Proof.preR q3 _ _ _ 3 (@RankCircuits.Cash.Proof.epsR ℝ q7 q12)
                                                                        have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q27 rfl
                                                                        have q29 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q8 RankCircuits.Cash.Proof.eps q8 3 (@RankCircuits.Cash.Proof.epsR ℝ q7 q8)
                                                                        have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q29 (@Eq.refl Bool true)
                                                                        let q31 := RankCircuits.Cash.Proof.pre q3 3 q12
                                                                        let q32 := RankCircuits.Cash.Proof.pre q3 3 q8
                                                                        have q33 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q31) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q32)
                                                                        have q34 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q28 q30 q33
                                                                        have q36 := @RankCircuits.Cash.Proof.epsL ℝ q7 RankCircuits.Cash.Proof.eps
                                                                        have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q36) rfl
                                                                        have q38 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)) q37
                                                                        have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 1 q36) rfl
                                                                        have q40 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q38 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q3) q39
                                                                        have q41 := RankCircuits.Cash.Proof.preL q3 _ _ _ 3 (@RankCircuits.Cash.Proof.epsL ℝ q7 q8)
                                                                        have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
                                                                        have q43 := @RankCircuits.Cash.Proof.ajs ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q32) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                        have q44 := Grains.Proof.invert _ _ _ _ _ q40 (@RankCircuits.Cash.Proof.normAtom ℝ q7 (q4⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q26 rfl) q42 q43
                                                                        have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) q36 rfl
                                                                        have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q32) (@Eq.refl Bool true)
                                                                        have q47 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q32)
                                                                        have q48 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q45 q46 q47
                                                                        have q50 := Grains.Proof.pre_pos _ 1 _ q24 Grains.Proof.eps_pos
                                                                        let q51 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
                                                                        have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q7 q51) rfl
                                                                        have q53 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q31 RankCircuits.Cash.Proof.eps q31 1 (@RankCircuits.Cash.Proof.epsR ℝ q7 q31)
                                                                        have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q53 (@Eq.refl Bool true)
                                                                        let q55 := RankCircuits.Cash.Proof.pre q5 1 q31
                                                                        have q56 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q51) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q55)
                                                                        have q57 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q52 q54 q56
                                                                        have q59 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q12)
                                                                        have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q59 rfl
                                                                        have q61 := @RankCircuits.Cash.Proof.ajs ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 1 q12)) (RankCircuits.Cash.Proof.leaf
                                                                          ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                        have q62 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q5) (@RankCircuits.Cash.Proof.normAtom ℝ q7 q6) (Grains.Proof.pos
                                                                          (⟨1, 0, 0⟩) _ q50 rfl) q60 q61
                                                                        let q63 := RankCircuits.Cash.Proof.pre q3 3 RankCircuits.Cash.Proof.eps
                                                                        have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q7 q63) rfl
                                                                        have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q5 _ _ _ 1 q27) rfl
                                                                        have q66 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q63) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q55)
                                                                        have q67 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q64 q65 q66
                                                                        have q69 := Grains.Proof.step _ _ _ q24 (@Grains.Proof.head q5 q3 1000000 _ (@Grains.Proof.tail _ q5 64 _ q23)) 0 3 _ 3 _ _ (Grains.Proof.nil q3) rfl
                                                                        have q70 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q21 q22) (Grains.Proof.head _ _ _ _ q23) 1 0 _ 2999999 RankCircuits.Cash.Proof.eps q63 q69 rfl
                                                                        have q71 := Grains.Proof.step _ _ _ q21 q22 0 0 _ 191999936 q51 q63 q70 rfl
                                                                        have q72 := Grains.Proof.step _ _ _ q20 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                          (Scale.grain P.s))))) 0 0 _ 6143997952 q51 q63 q71 rfl
                                                                        have q73 := Grains.Proof.step _ _ _ q19 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                          (Scale.grain P.s)))) 0 0 _ 196607934464 q51 q63 q72 rfl
                                                                        have q74 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q18 0 0 _ 196607934464 q51 q63 q73 rfl
                                                                        let q75 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q63
                                                                        have q76 := Grains.Proof.repay 1000000 196607934464 13 q51 q63 (RankCircuits.Cash.Proof.node q75 (RankCircuits.Cash.Proof.leaf
                                                                          ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q51)) (Grains.Proof.b_one 1000000 rfl) q74 rfl
                                                                          (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                        have q77 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                                        have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                          (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q63) rfl
                                                                        have q79 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                                          (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q51) rfl
                                                                        let q80 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q51
                                                                        have q81 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf
                                                                          ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q63) q80
                                                                        have q82 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q78 q79 q81
                                                                        have q83 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q76 q77 q82
                                                                        have q84 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q26 rfl
                                                                        have q85 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q63 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                          (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                          (⟨1, 0, 0⟩) rfl
                                                                        have q86 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q85 (@RankCircuits.Cash.Proof.aj ℝ q7 q75 q80)
                                                                        have q87 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q83 q84 q86
                                                                        have q89 := fun (q1 : ¬2 / q4 ≤ q6) => have q17 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q16
                                                                          (@RankCircuits.Cash.Proof.negLE ℝ _ _ q6 q1) :); have q35 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q17 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q26 rfl) q34 :);
                                                                          have q49 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q35 (RankCircuits.Cash.Proof.heqMul _ _ _ q44 q48)
                                                                          (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q32 _ _ (@Eq.refl Bool true))
                                                                          (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q58 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q49 (Grains.Proof.pos
                                                                          (⟨1, 0, 0⟩) _ q50 rfl) q57 :); have q68 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q58 (RankCircuits.Cash.Proof.heqMul _ _ _ q62 q67)
                                                                          (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q55 _ _ (@Eq.refl Bool true))
                                                                          (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                                          have q88 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q68 q87
                                                                          (@RankCircuits.Cash.Proof.both ℝ _ _ _ q75 q80 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q63 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q51 _ _
                                                                          (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q88 :)
                                                                        exact Classical.byContradiction q89))

/-- Heated pre-quote gives a quote: even hot joints hold by smoothing. -/
theorem hot_quote : B.Quoted E (n.hot r) :=
  (n.hot_pre r).quote n (fun j h hv => n.hot_add r hv
    (.ofFamily fun i => ⟨j.list.slot i,B.joint_atom h i⟩)
    (j.size.trans (by (set_option backward.isDefEq.respectTransparency false in
                       let q2 := Scale.T P.s
                       let q3 := 2 * q2
                       let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                       have q5 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast P.s.M)
                       have q6 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast q2)
                       let q7 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps
                       have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q7) rfl
                       have q9 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 2) q6 q8
                       have q10 := Eq.trans (@RankCircuits.Cash.Rules.castNatMul ℝ q4 2 q2) q9
                       have q11 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q10 (@RankCircuits.Cash.Proof.normOne ℝ q4) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                       have q12 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q13 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q7 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                       have q14 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                       have q15 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q12 q13 q14
                       have q16 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q3) RankCircuits.Cash.Proof.eps) _ _ q11 q15
                       have q17 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q5 q16 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                       have q19 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                       have q20 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q19
                       have q21 := Grains.Proof.lower _ _ _ q20 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                       have q22 := Grains.Proof.lower _ _ _ q21 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                       have q23 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                       have q24 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                       have q25 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q22 q23) (Grains.Proof.head _ _ _ _ q24)
                       have q26 := Grains.Proof.step _ _ _ q25 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q24)) 0 1 _ 1 _ _ (Grains.Proof.nil (Nat.cast q2)) rfl
                       have q27 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q22 q23) (Grains.Proof.head _ _ _ _ q24) 1 0 _ 999999 RankCircuits.Cash.Proof.eps q7 q26 rfl
                       let q28 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast P.s.M) 1 RankCircuits.Cash.Proof.eps
                       have q29 := Grains.Proof.step _ _ _ q22 q23 0 0 _ 63999936 q28 q7 q27 rfl
                       have q30 := Grains.Proof.step _ _ _ q21 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2047997952 q28 q7 q29 rfl
                       have q31 := Grains.Proof.step _ _ _ q20 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65535934464 q28 q7 q30 rfl
                       have q32 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 65535934464 q28 q7 q31 rfl
                       have q33 := Grains.Proof.repay 1000000 65535934464 13 q28 q7 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (RankCircuits.Cash.Proof.leaf
                         ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q28)) (Grains.Proof.b_one 1000000 rfl) q32 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                       have q34 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                       have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                         (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q7) rfl
                       have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                         (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q28) rfl
                       let q37 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q28
                       have q38 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q7) q37
                       have q39 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q35 q36 q38
                       have q40 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q33 q34 q39
                       have q41 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                       have q42 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q40 q41 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q37 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q37))
                       have q43 := Grains.Proof.lower _ _ _ q25 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q24))
                       have q44 := Grains.Proof.pre_pos _ 1 _ q43 Grains.Proof.eps_pos
                       have q45 := Grains.Proof.pos (⟨1999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q44 rfl
                       have q46 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q7 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                         (⟨1999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨2, 0, 0⟩) rfl
                       let q47 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q7
                       have q48 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q47
                       have q49 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q47) q37
                       have q50 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q46 q48) q49
                       have q51 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q42 q45 q50
                       have q53 := fun (q1 : ¬P.s.M ≤ q3) => have q18 := (@RankCircuits.Cash.Proof.sendGap ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) q3 P.s.M rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                         have q52 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q17 q18) q51 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q37 _ _ _
                         (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q47 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q7 _ _ rfl) q14) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q28 _ _ rfl) q14) :);
                         (RankCircuits.Cash.Proof.hfalse q52 :)
                       exact Classical.byContradiction q53)))
    (B.small h))

end Near

/-- Cold batch price via any aligned table, even off the ray. -/
theorem Aligned.fare {p} (e : s.Aligned x p) (n : s.Near x)
    (b : Multiset (B.Gen none)) (size : b.card ≤ P.s.T ^ 150) :
    |s.fare x b - (b.map fun i => p.cost none i.val).sum| ≤ 1 / (P.s.T : ℝ)^400 := by
  obtain ⟨l,rfl⟩ := SlotList.bag_onto b
  rw [s.fare_eq x (Book.pile_bag l), ← l.total_bag, SlotList.total_congr
    (g := fun i => x.value s.mask i.val)
    (f := fun i => p.cost none i.val)
    (fun j => e _ (B.atom (l.slot j).property).toSmall)]
  exact n.atoms (fun j => (l.slot j).property) (l.card_bag.symm.trans_le size)

namespace Near
variable (n : s.Near x) (r : Ray B)

set_option maxHeartbeats 4000000 in
/-- For any mode, the heated quote's individual atom prices predict raw price
of the full ray batch. (Batch need not be small, so we do *not* price the
juxtaposition by the quote itself.) -/
theorem hot_batch (v) :
    |r.k * (r.row v).total (fun i => (n.hot r).cost v i.val) -
      s.fare x (r.k • (r.row v).bag)| ≤ r.k / (P.s.T : ℝ)^2 := by
  by_cases hv : v = none
  · subst v
    have h := (n.hot_pre r).aligned.fare n (r.k • (r.row none).bag)
      (by rw [Multiset.card_nsmul,SlotList.card_bag]
          (set_option backward.isDefEq.respectTransparency false in
           let q2 := SlotList.size (r.row none)
           let q3 := Scale.T P.s
           let q4 := q3 ^ 150
           let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
           have q6 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Nat.cast r.k)
           have q7 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Nat.cast q2)
           let q8 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps
           have q9 := RankCircuits.Cash.Proof.preL (Nat.cast r.k) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q8)
           have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 (@Eq.refl Bool true)
           have q11 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q6 q7 q10
           have q12 := Eq.trans (@RankCircuits.Cash.Rules.castNatMul ℝ q5 r.k q2) q11
           have q13 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
           let q14 : ℝ := Nat.cast q3
           have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 1 1 q13) rfl
           have q16 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q15
           have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 2 2 q13) rfl
           have q18 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q16 q17
           have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 4 4 q13) rfl
           have q20 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q18 q19
           have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 8 1 q13) rfl
           have q22 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q20 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q14) q21
           have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 9 9 q13) rfl
           have q24 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q22 q23
           have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 18 18 q13) rfl
           have q26 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q24 q25
           have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 36 1 q13) rfl
           have q28 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q26 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q14) q27
           have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 37 37 q13) rfl
           have q30 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q28 q29
           have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 74 1 q13) rfl
           have q32 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q30 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q14) q31
           have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 75 75 q13) rfl
           have q34 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q32 q33
           have q35 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q5 q3 150) q34
           have q36 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q35 (@RankCircuits.Cash.Proof.normOne ℝ q5) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
           have q37 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           let q38 := RankCircuits.Cash.Proof.pre q14 150 RankCircuits.Cash.Proof.eps
           have q39 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q40 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
           have q41 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q37 q39 q40
           have q42 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q4) RankCircuits.Cash.Proof.eps) _ _ q36 q41
           have q43 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q12 q42 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
           have q45 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ q6 (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) q40)
             (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Rules.natNonneg ℝ q5 r.k)
           have q46 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre q14 1 RankCircuits.Cash.Proof.eps)
           have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q46 rfl
           have q48 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 2) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q14) q47
           have q49 := Eq.trans (@RankCircuits.Cash.Rules.castNatMul ℝ q5 2 q3) q48
           have q50 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q51 := @RankCircuits.Cash.Proof.normNeg ℝ _ (Nat.cast q2) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8) q7 q50
           have q52 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre q14 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
           have q53 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q49 q51 q52
           have q54 := @RankCircuits.Cash.Proof.sendCmp ℝ q5 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q2 (2 * q3) (@Ray.size P B r none)
           let q55 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast r.k) 1 RankCircuits.Cash.Proof.eps
           have q56 := RankCircuits.Cash.Proof.preR q14 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q55)
           have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q56 rfl
           have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q9 rfl
           let q59 := RankCircuits.Cash.Proof.pre q14 1 q55
           have q60 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q59) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast r.k) 1 q8))
           have q61 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q57 q58 q60
           have q62 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q45 (RankCircuits.Cash.Proof.certify _ _ _ _ q53 q54) q61
           have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 3 3 q13) rfl
           have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 2 1 q13) rfl
           have q66 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q16 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q14) q65
           have q67 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q66 q64
           have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 6 1 q13) rfl
           have q69 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q67 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q14) q68
           have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 7 7 q13) rfl
           have q71 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q69 q70
           have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 14 1 q13) rfl
           have q73 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q71 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q14) q72
           have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 15 15 q13) rfl
           have q75 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q73 q74
           have q76 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q5 q3 30) q75
           have q77 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q78 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q14 30 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q55)
           have q79 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q76 (RankCircuits.Cash.Proof.normNeg _ _ _ q6 q77) q78
           have q80 := @RankCircuits.Cash.Proof.sendCmp ℝ q5 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge r.k (q3 ^ 30 :) (@Ray.hi P B r)
           have q81 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
           have q82 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q81
           have q83 := Grains.Proof.lower _ _ _ q82 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
           have q84 := Grains.Proof.lower _ _ _ q83 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
           have q85 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
           have q86 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
           have q87 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q84 q85) (Grains.Proof.head _ _ _ _ q86)
           have q88 := Grains.Proof.lower _ _ _ q87 (@Grains.Proof.head _ q14 1000000 _ (@Grains.Proof.tail _ _ 64 _ q86))
           have q89 := Grains.Proof.pre_pos _ 1 _ q88 Grains.Proof.eps_pos
           have q90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 30 1 q13) rfl
           have q91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q56 rfl
           let q92 := RankCircuits.Cash.Proof.pre q14 31 RankCircuits.Cash.Proof.eps
           let q93 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q92
           have q94 := @RankCircuits.Cash.Proof.ajs ℝ q5 q93 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q59)
           have q95 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q90 q91 q94
           have q96 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q79 q80) (Grains.Proof.pos (⟨2, 0, 0⟩) _ q89 rfl) q95
           have q97 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q59 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
           let q98 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q38
           have q99 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q97 (@RankCircuits.Cash.Proof.azl ℝ q5 q98)
           have q100 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q98
           have q101 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q98) q93
           have q102 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q99 q100) q101
           have q104 := Grains.Proof.step _ _ _ q87 (@Grains.Proof.head _ q14 1000000 _ (@Grains.Proof.tail _ _ 64 _ q86)) 31 150 _ 119 _ _ (Grains.Proof.nil q14) rfl
           have q105 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q84 q85) (Grains.Proof.head _ _ _ _ q86) 0 0 _ 119000000 q92 q38 q104 rfl
           have q106 := Grains.Proof.step _ _ _ q84 q85 0 0 _ 7616000000 q92 q38 q105 rfl
           have q107 := Grains.Proof.step _ _ _ q83 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 243712000000 q92 q38 q106 rfl
           have q108 := Grains.Proof.step _ _ _ q82 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 7798784000000 q92 q38 q107 rfl
           have q109 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q81 0 0 _ 7798784000000 q92 q38 q108 rfl
           let q110 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q38
           have q111 := Grains.Proof.repay 1000000 7798784000000 13 q92 q38 (RankCircuits.Cash.Proof.node q110 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q92))
             (Grains.Proof.b_one 1000000 rfl) q109 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
           have q112 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
           have q113 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
             (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q38) rfl
           have q114 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
             (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q92) rfl
           let q115 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q92
           have q116 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q38) q115
           have q117 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q113 q114 q116
           have q118 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q111 q112 q117
           have q119 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
           have q120 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q118 q119 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q115 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q115))
           have q121 := Grains.Proof.pre_pos _ 150 _ q88 Grains.Proof.eps_pos
           have q122 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q121 rfl
           have q123 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q110
           have q124 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q38 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
             (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
           have q125 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q124 q123
           have q126 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q110) q115
           have q127 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q125 q126
           have q128 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q120 q122 q127
           have q130 := fun (q1 : ¬r.k * q2 ≤ q4) => have q44 := (@RankCircuits.Cash.Proof.sendGap ℝ q5 ℕ (RankCircuits.Cash.embeddingNat ℝ) q4 (r.k * q2) rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
             have q63 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q43 q44) q62 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
             (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
             (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q103 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q63 q96 q102 :);
             have q129 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q103 q128 (@RankCircuits.Cash.Proof.both ℝ _ _ q93 _ q115 _ _ _
             (@RankCircuits.Cash.Proof.both ℝ _ _ q98 _ q110 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q38 _ _ (@Eq.refl Bool true)) q40)
             (@RankCircuits.Cash.Proof.cLeaf ℝ _ q92 _ _ (@Eq.refl Bool true)) q40) :); (RankCircuits.Cash.Proof.hfalse q129 :)
           exact Classical.byContradiction q130))
    rw [Multiset.map_nsmul,Multiset.sum_nsmul,← SlotList.total_bag,nsmul_eq_mul] at h
    rw [abs_sub_comm]
    exact h.trans (by (set_option backward.isDefEq.respectTransparency false in
                       let q2 : ℝ := Nat.cast (Scale.T P.s)
                       let q3 := q2 ^ 400
                       let q4 : ℝ := Nat.cast r.k
                       let q5 := q2 ^ 2
                       let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                       have q7 := @RankCircuits.Cash.Rules.castNatPow ℝ q6 (Scale.T P.s) 12
                       have q8 := @RankCircuits.Cash.Proof.epsL ℝ q6 RankCircuits.Cash.Proof.eps
                       have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q8) rfl
                       have q10 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q9
                       have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 1 q8) rfl
                       have q12 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q10 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q11
                       have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 3 3 q8) rfl
                       have q14 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q12 q13
                       have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 6 6 q8) rfl
                       have q16 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q14 q15
                       have q17 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre q2 12 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q18 := RankCircuits.Cash.Proof.normNeg _ _ _ (Eq.trans q7 q16) q17
                       have q19 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q18 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                       have q20 := @RankCircuits.Cash.Proof.sendCmp ℝ q6 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Scale.T P.s ^ 12 :) r.k (@Ray.lo P B r)
                       have q21 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                       have q22 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q21
                       have q23 := Grains.Proof.lower _ _ _ q22 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                       have q24 := Grains.Proof.lower _ _ _ q23 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                       have q25 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                       have q26 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                       have q27 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q24 q25) (Grains.Proof.head _ _ _ _ q26)
                       have q28 := Grains.Proof.lower _ _ _ q27 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q26))
                       have q29 := Grains.Proof.pre_pos _ 398 _ q28 Grains.Proof.eps_pos
                       have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 12 398 q8) rfl
                       let q31 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
                       have q32 := RankCircuits.Cash.Proof.preR q2 _ _ _ 398 (@RankCircuits.Cash.Proof.epsR ℝ q6 q31)
                       have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
                       let q34 := RankCircuits.Cash.Proof.pre q2 410 RankCircuits.Cash.Proof.eps
                       have q35 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q34) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 398 q31))
                       have q36 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q30 q33 q35
                       have q37 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q19 q20) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q29 rfl) q36
                       have q38 := Grains.Proof.pre_pos _ 2 _ q28 Grains.Proof.eps_pos
                       let q39 := RankCircuits.Cash.Proof.pre q3⁻¹ 1 RankCircuits.Cash.Proof.eps
                       have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q39) (@Eq.refl Bool true)
                       have q41 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) (@RankCircuits.Cash.Proof.normAtom ℝ q6 (q3⁻¹)) q40
                       have q42 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q6 1 q3) q41
                       let q43 := RankCircuits.Cash.Proof.pre q5⁻¹ 1 RankCircuits.Cash.Proof.eps
                       have q44 := RankCircuits.Cash.Proof.preL q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q43)
                       have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q44 (@Eq.refl Bool true)
                       have q46 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) (@RankCircuits.Cash.Proof.normAtom ℝ q6 (q5⁻¹)) q45
                       have q47 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q6 q4 q5) q46
                       let q48 := RankCircuits.Cash.Proof.pre q4 1 q43
                       have q49 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q50 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q42 (RankCircuits.Cash.Proof.normNeg _ _ _ q47 q49) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                       have q52 := Grains.Proof.pre_pos _ 400 _ q28 Grains.Proof.eps_pos
                       have q53 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q39 RankCircuits.Cash.Proof.eps q39 400 (@RankCircuits.Cash.Proof.epsR ℝ q6 q39)
                       have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q53 (@Eq.refl Bool true)
                       have q55 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q48 RankCircuits.Cash.Proof.eps q48 400 (@RankCircuits.Cash.Proof.epsR ℝ q6 q48)
                       have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q55 (@Eq.refl Bool true)
                       let q57 := RankCircuits.Cash.Proof.pre q2 400 q39
                       let q58 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q57
                       have q59 := @RankCircuits.Cash.Proof.aj ℝ q6 q58 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 400 q48))
                       have q60 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q54 q56 q59
                       have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 24 1 q8) rfl
                       have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 12 12 q8) rfl
                       have q64 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q16 q63
                       have q65 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q64 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q62
                       have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 25 25 q8) rfl
                       have q67 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q65 q66
                       have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 50 50 q8) rfl
                       have q69 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q67 q68
                       have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 100 100 q8) rfl
                       have q71 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q69 q70
                       have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 200 200 q8) rfl
                       have q73 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q71 q72
                       have q74 := RankCircuits.Cash.Proof.preL q2 _ _ _ 400 (@RankCircuits.Cash.Proof.epsL ℝ q6 q39)
                       have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q74 rfl
                       have q76 := @RankCircuits.Cash.Proof.ajs ℝ q6 q58 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                       have q77 := Grains.Proof.invert q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 400 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q39) q58
                         (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q58) q73 (@RankCircuits.Cash.Proof.normAtom ℝ q6 (q3⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q52 rfl) q75 q76
                       have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q8 rfl
                       have q79 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q57) (@Eq.refl Bool true)
                       have q80 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q57)
                       have q81 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q78 q79 q80
                       let q83 := RankCircuits.Cash.Proof.pre q2 2 RankCircuits.Cash.Proof.eps
                       have q84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q83) rfl
                       have q85 := RankCircuits.Cash.Proof.preB q2 _ _ _ 400 2 (@RankCircuits.Cash.Proof.epsR ℝ q6 q48)
                       have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q85 rfl
                       let q87 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q83
                       let q88 := RankCircuits.Cash.Proof.pre q2 402 q48
                       have q89 := @RankCircuits.Cash.Proof.aj ℝ q6 q87 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q88)
                       have q90 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q84 q86 q89
                       have q92 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q43 RankCircuits.Cash.Proof.eps q43 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q43)
                       have q93 := @RankCircuits.Cash.Proof.preB ℝ _ q2 q43 q31 q48 2 400 q92
                       have q94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q93 (@Eq.refl Bool true)
                       let q95 := RankCircuits.Cash.Proof.pre q2 400 q31
                       have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q95) (@Eq.refl Bool true)
                       let q97 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q95
                       have q98 := @RankCircuits.Cash.Proof.aj ℝ q6 q97 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q88)
                       have q99 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q96 q94 q98
                       have q100 := RankCircuits.Cash.Proof.preL q2 _ _ _ 2 (@RankCircuits.Cash.Proof.epsL ℝ q6 q43)
                       have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q100 rfl
                       have q102 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 2 q43)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                       have q103 := Grains.Proof.invert _ _ _ _ _ q10 (@RankCircuits.Cash.Proof.normAtom ℝ q6 (q5⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q38 rfl) q101 q102
                       have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q83) rfl
                       have q106 := RankCircuits.Cash.Proof.preB q2 _ _ _ 2 398 (@RankCircuits.Cash.Proof.epsL ℝ q6 q31)
                       have q107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q106 rfl
                       have q108 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q105 q107 (@RankCircuits.Cash.Proof.aj ℝ q6 q87 q97)
                       have q111 := Grains.Proof.step _ _ _ q27 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q26)) 0 410 _ 410 _ _ (Grains.Proof.nil q2) rfl
                       have q112 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q24 q25) (Grains.Proof.head _ _ _ _ q26) 0 0 _ 410000000 RankCircuits.Cash.Proof.eps q34 q111 rfl
                       have q113 := Grains.Proof.step _ _ _ q24 q25 0 0 _ 26240000000 RankCircuits.Cash.Proof.eps q34 q112 rfl
                       have q114 := Grains.Proof.step _ _ _ q23 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                         (Scale.grain P.s))))) 0 0 _ 839680000000 RankCircuits.Cash.Proof.eps q34 q113 rfl
                       have q115 := Grains.Proof.step _ _ _ q22 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 26869760000000 RankCircuits.Cash.Proof.eps q34 q114 rfl
                       have q116 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q21 0 0 _ 26869760000000 RankCircuits.Cash.Proof.eps q34 q115 rfl
                       let q117 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q34
                       have q118 := Grains.Proof.repay 1000000 26869760000000 13 RankCircuits.Cash.Proof.eps q34 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                         ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q117) (Grains.Proof.b_one 1000000 rfl) q116 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                       have q119 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                       have q120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                         (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) q8 rfl
                       have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                         (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q34) rfl
                       have q122 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                         ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q34)
                       have q123 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q120 q121 q122
                       have q124 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q118 q119 q123
                       have q125 := Grains.Proof.pre_pos _ 410 _ q28 Grains.Proof.eps_pos
                       have q126 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q125 rfl
                       have q127 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q117
                       have q128 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q34 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                         (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                       have q129 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q128 q127
                       have q130 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q124 q126 q129
                       have q132 := fun (q1 : ¬1 / q3 ≤ q4 / q5) => have q51 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q50 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                         have q61 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q51 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q52 rfl) q60 :); have q82 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q61
                         (RankCircuits.Cash.Proof.heqMul _ _ _ q77 q81) (@RankCircuits.Cash.Proof.left0 ℝ _ q58 _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q58 _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q57 _ _ (@Eq.refl Bool true))
                         (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q91 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q82 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q38 rfl) q90 :);
                         have q104 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q91 (RankCircuits.Cash.Proof.heqMul _ _ _ q103 q99) (@RankCircuits.Cash.Proof.both ℝ _ q87 _ q97 _ _ _ _
                         (@RankCircuits.Cash.Proof.aj ℝ _ q87 q97) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q88 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) :);
                         have q109 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q38 rfl) q104 q108 :);
                         have q110 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q37 q109 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                         (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) :);
                         have q131 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q110 q130 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q117 _ _ _
                         (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q34 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q131 :)
                       exact Classical.byContradiction q132))
  · rw [n.hot_total r hv]
    exact (n.window r v).batch

end Near
end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
