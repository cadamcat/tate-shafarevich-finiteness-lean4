-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.API.Clamp

public import OAI.NumberTheory.EllipticRank.Inv.Lock.Score
public import OAI.NumberTheory.EllipticRank.Inv.Lock.Peel

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E}

/-- Production task: realize one child (false: kernel, true: image). -/
abbrev Task (P : Palette) := P.C.Fork × Bool

/-- Fork whose sources are already visible. -/
structure Feed (C : P.Cabinet) (f : P.C.Fork) : Prop where
  good : P.GoodFork f
  fits : C.Fits f.input.slots

/-- Production blueprint. False variant also measures projection price. -/
@[implicit_reducible]
def printBlock (f : P.C.Fork) (b : Bool) : P.QueryBlock :=
  f.input.proj (if b then -1 else 0) (if b then 0 else 1)

/-- One stamp ready as output for this task (mask specifies input representatives). -/
structure Certified (μ : P.Mask) (f : P.C.Fork) (b : Bool)
    (x : State W) (d : ℝ) (s : P.Stamp) : Prop where
  plenty : x.w.Plenty d ⟨(f.child b).shape,s⟩
  sharp : s.err ≤ P.precision f.depth
  witness : Witness x.w (μ.portfolio f.input) b s

variable {C : P.Cabinet} {μ : P.Mask} {x : State W} {d : ℝ} {f : P.C.Fork}

theorem slots_blueprint {K I : Shape P.g} (u : Bundle P.W (K.prod I)) (b) :
    (blueprint u b).slots = u.slots := rfl

theorem slots_printBlock (f : P.C.Fork) (b) :
    (printBlock f b).slots = f.input.slots := rfl

theorem map_printBlock (μ : P.Mask) (f : P.C.Fork) (b) :
    (printBlock f b).map μ.play = blueprint (μ.portfolio f.input) b := rfl

theorem value_false (μ : P.Mask) (x : State W) (f : P.C.Fork) :
    x.value μ (printBlock f false) = x.w.q.proj (μ.portfolio f.input) := rfl

theorem Feed.small (h : Feed C f) : C.Small f.input.slots :=
  ⟨show f.src.size ≤ _ by (set_option backward.isDefEq.respectTransparency false in
                           let q2 := SlotList.size (Catalog.Fork.src f)
                           let q3 := P.s.M ^ 5
                           let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                           have q5 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast q2)
                           have q6 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                           let q7 : ℝ := Nat.cast P.s.M
                           have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 1 1 q6) rfl
                           have q9 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q8
                           have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 2 2 q6) rfl
                           have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 4 1 q6) rfl
                           have q12 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q9 q10) (@RankCircuits.Cash.Proof.normAtom ℝ q4 q7) q11
                           have q13 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q4 P.s.M 5) q12
                           have q14 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q13 (@RankCircuits.Cash.Proof.normOne ℝ q4) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                           have q15 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           let q16 := RankCircuits.Cash.Proof.pre q7 5 RankCircuits.Cash.Proof.eps
                           have q17 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q18 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                           have q19 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q15 q17 q18
                           have q20 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q3) RankCircuits.Cash.Proof.eps) _ _ q14 q19
                           have q21 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q5 q20 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                           have q23 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q2 P.s.M (GoodFork.size (good h))
                           have q24 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           let q25 := RankCircuits.Cash.Proof.pre q7 1 RankCircuits.Cash.Proof.eps
                           have q26 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q25) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps))
                           have q27 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q7) (RankCircuits.Cash.Proof.normNeg _ _ _ q5 q24) q26
                           have q29 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                           have q30 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q29
                           have q31 := Grains.Proof.lower _ _ _ q30 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                           have q32 := Grains.Proof.lower _ _ _ q31 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                           have q33 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                           have q34 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                           have q35 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q32 q33) (Grains.Proof.head _ _ _ _ q34) 1 5 _ 4 _ _ (Grains.Proof.nil q7) rfl
                           have q36 := Grains.Proof.step _ _ _ q32 q33 0 0 _ 256 q25 q16 q35 rfl
                           have q37 := Grains.Proof.step _ _ _ q31 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 8192 q25 q16 q36 rfl
                           have q38 := Grains.Proof.step _ _ _ q30 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 262144 q25 q16 q37 rfl
                           have q39 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 262144 q25 q16 q38 rfl
                           let q40 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q16
                           have q41 := Grains.Proof.repay 1000000 262144 13 q25 q16 (RankCircuits.Cash.Proof.node q40 (RankCircuits.Cash.Proof.leaf
                             ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q25)) (Grains.Proof.b_one 1000000 rfl) q39 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                           have q42 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                           have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                             (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q16) rfl
                           have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                             (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q25) rfl
                           let q45 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q25
                           have q46 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q16) q45
                           have q47 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q43 q44 q46
                           have q48 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q41 q42 q47
                           have q49 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                           have q50 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q48 q49 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                           have q51 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q32 q33) (Grains.Proof.head _ _ _ _ q34)
                           have q52 := Grains.Proof.pre_pos _ 5 _ q51 Grains.Proof.eps_pos
                           have q53 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q52 rfl
                           have q54 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q16 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                             (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                           have q55 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q54 (@RankCircuits.Cash.Proof.aj ℝ q4 q40 q45)
                           have q56 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q40 q45)
                           have q57 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q50 q53 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q55 q56)
                           have q59 := fun (q1 : ¬q2 ≤ q3) => have q22 := (@RankCircuits.Cash.Proof.sendGap ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) q3 q2 rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                             have q28 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q21 q22) (RankCircuits.Cash.Proof.certify _ _ _ _ q27 q23) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                             (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q24 (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                             have q58 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q28 q57 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                             (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q40 q45 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q16 _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q25 _ _ rfl) q18) q18) :);
                             (RankCircuits.Cash.Proof.hfalse q58 :)
                           exact Classical.byContradiction q59),h.fits⟩

theorem Feed.probe (h : Feed C f) (b) : C.Probe (printBlock f b) :=
  ⟨h.small, Bundle.clamp_proj _ _ _
    (by cases b <;> simp; (set_option backward.isDefEq.respectTransparency false in
                           have q2 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                           have q3 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q2
                           have q4 := Grains.Proof.lower _ _ _ q3 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                           have q5 := Grains.Proof.lower _ _ _ q4 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                           have q6 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                           have q7 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                           have q8 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q5 q6) (Grains.Proof.head _ _ _ _ q7)
                           have q9 := Grains.Proof.pre_pos _ 1 _ q8 Grains.Proof.eps_pos
                           let q10 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                           have q11 := @RankCircuits.Cash.Proof.normAtom ℝ q10 (Nat.cast P.s.M)
                           have q12 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q11 (@RankCircuits.Cash.Proof.normOne ℝ q10) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                           have q13 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q14 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 (RankCircuits.Cash.Proof.pre (Nat.cast P.s.M) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q15 := @RankCircuits.Cash.Proof.azl ℝ q10 RankCircuits.Cash.Proof.z
                           have q16 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q13 q14 q15
                           have q17 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast P.s.M) RankCircuits.Cash.Proof.eps) _ _ q12 q16
                           have q18 := @RankCircuits.Cash.Proof.azl ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast P.s.M) 1 RankCircuits.Cash.Proof.eps))
                           have q19 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q10 1) q17 (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q13 q18)
                           have q21 := @RankCircuits.Cash.Proof.epsR ℝ q10 (RankCircuits.Cash.Proof.pre (Nat.cast P.s.M) 1 RankCircuits.Cash.Proof.eps)
                           have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q21 rfl
                           have q24 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                           have q25 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q27 := fun (q1 : ¬1 ≤ P.s.M) => have q20 := (@RankCircuits.Cash.Proof.sendGap ℝ q10 ℕ (RankCircuits.Cash.embeddingNat ℝ) P.s.M 1 rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                             have q23 := (Grains.Proof.reduce _ _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q9 rfl) (RankCircuits.Cash.Proof.certify _ _ _ _ q19 q20) q22 :); have q26 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q23 q24 q25 :);
                             (RankCircuits.Cash.Proof.hfalse q26 :)
                           exact Classical.byContradiction q27)) (by cases b <;> simp; (set_option backward.isDefEq.respectTransparency false in
                                                                                        have q2 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                                                        have q3 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q2
                                                                                        have q4 := Grains.Proof.lower _ _ _ q3 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                                                        have q5 := Grains.Proof.lower _ _ _ q4 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                                          (Scale.grain P.s)))))
                                                                                        have q6 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                                          (Scale.grain P.s)))))
                                                                                        have q7 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                                          (Scale.grain P.s)))))
                                                                                        have q8 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q5 q6) (Grains.Proof.head _ _ _ _ q7)
                                                                                        have q9 := Grains.Proof.pre_pos _ 1 _ q8 Grains.Proof.eps_pos
                                                                                        let q10 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                        have q11 := @RankCircuits.Cash.Proof.normAtom ℝ q10 (Nat.cast P.s.M)
                                                                                        have q12 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q11 (@RankCircuits.Cash.Proof.normOne ℝ q10)
                                                                                          (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                                        have q13 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                        have q14 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 (RankCircuits.Cash.Proof.pre (Nat.cast P.s.M) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩)
                                                                                          (⟨0, 1, 0⟩) rfl
                                                                                        have q15 := @RankCircuits.Cash.Proof.azl ℝ q10 RankCircuits.Cash.Proof.z
                                                                                        have q16 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q13 q14 q15
                                                                                        have q17 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast P.s.M) RankCircuits.Cash.Proof.eps) _ _ q12 q16
                                                                                        have q18 := @RankCircuits.Cash.Proof.azl ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                          (Nat.cast P.s.M) 1 RankCircuits.Cash.Proof.eps))
                                                                                        have q19 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q10 1) q17 (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q13 q18)
                                                                                        have q21 := @RankCircuits.Cash.Proof.epsR ℝ q10 (RankCircuits.Cash.Proof.pre (Nat.cast P.s.M) 1 RankCircuits.Cash.Proof.eps)
                                                                                        have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q21 rfl
                                                                                        have q24 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                                                                        have q25 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                        have q27 := fun (q1 : ¬1 ≤ P.s.M) => have q20 := (@RankCircuits.Cash.Proof.sendGap ℝ q10 ℕ (RankCircuits.Cash.embeddingNat ℝ) P.s.M 1 rfl
                                                                                          (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q23 := (Grains.Proof.reduce _ _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q9 rfl)
                                                                                          (RankCircuits.Cash.Proof.certify _ _ _ _ q19 q20) q22 :); have q26 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q23 q24 q25 :);
                                                                                          (RankCircuits.Cash.Proof.hfalse q26 :)
                                                                                        exact Classical.byContradiction q27))⟩

theorem Feed.vol (h : Feed C f) : (f.K.shape.prod f.I.shape).vol ≤ P.s.M := by
  rw [← Shape.vol_eq_of_iso f.e]
  exact h.good.vol

namespace Ready

variable (r : Ready C μ x d)
include r

theorem fork (h : Feed C f) :
    x.w.Rich d (μ.portfolio f.input).slots :=
  r.rich h.fits

theorem fork_err (h : Feed C f) :
    we (μ.portfolio f.input) ≤ P.s.M * P.precision (f.depth-1) := by
  unfold we
  simp only [_root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_eq, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.card_bag, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.port_seed, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.l_wrap, _root_.OAI.NumberTheory.EllipticRank.Inv.Coupon.slots_saw, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.slots_blueprint, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Stamp.l_one, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_mk, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_pi, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_read, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.slots_printBlock, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Fork.l_input, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusI, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Rename.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.l_portfolio, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_turn, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusK, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_diff, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Tape.slots_block, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_copies, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_noop, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_key, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_tap, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_fuse, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_c, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_ofBag, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_aux, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_proj, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_pi]
  change f.src.total (fun t => (μ.tag t).err) ≤ _
  have hv : f.src.All C.Visible := h.fits
  refine (SlotList.total_bound (r := P.precision (f.depth-1)) ?_).trans ?_
  · intro i
    exact (r.sharp (hv i)).trans (prec_mono (Nat.le_sub_one_of_lt (f.arg_lt i)))
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 := precision P (Catalog.Fork.depth f - 1)
     let q3 : ℝ := Nat.cast P.s.M
     let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q5 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast (SlotList.size (Catalog.Fork.src f)))
     let q6 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size (Catalog.Fork.src f))) 1 RankCircuits.Cash.Proof.eps
     have q7 := RankCircuits.Cash.Proof.preR q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q4 q6)
     have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q7 rfl
     have q9 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q5 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q8
     let q10 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
     have q11 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q10)
     have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 (@Eq.refl Bool true)
     have q13 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q12
     have q14 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre q3 1 q10) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q15 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q9 (RankCircuits.Cash.Proof.normNeg _ _ _ q13 q14) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q17 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
     have q18 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q17
     have q19 := Grains.Proof.lower _ _ _ q18 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
     have q20 := Grains.Proof.lower _ _ _ q19 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q21 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q22 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q23 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q20 q21) (Grains.Proof.head _ _ _ _ q22)
     have q24 := Grains.Proof.lower _ _ _ q23 (@Grains.Proof.head q3 _ 1000000 _ (@Grains.Proof.tail _ q3 64 _ q22))
     have q25 := Grains.Proof.lower _ _ _ q24 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail q3 _ 1000000 _ (@Grains.Proof.tail _ q3 64 _ q22)))
     have q26 := Grains.Proof.pre_pos _ 1 _ q25 Grains.Proof.eps_pos
     let q27 : ℝ := Nat.cast (Scale.F P.s)
     have q28 := @RankCircuits.Cash.Proof.preR ℝ _ q27 q10 RankCircuits.Cash.Proof.eps q10 1 (@RankCircuits.Cash.Proof.epsR ℝ q4 q10)
     let q29 := RankCircuits.Cash.Proof.pre q27 1 q10
     have q30 := @RankCircuits.Cash.Proof.preL ℝ _ q3 q10 (RankCircuits.Cash.Proof.pre q27 1 RankCircuits.Cash.Proof.eps) q29 1 q28
     have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q30 (@Eq.refl Bool true)
     let q32 := RankCircuits.Cash.Proof.pre q2 1 q6
     have q33 := RankCircuits.Cash.Proof.preR q27 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q4 q32)
     have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 (@Eq.refl Bool true)
     let q35 := RankCircuits.Cash.Proof.pre q3 1 q29
     let q36 := RankCircuits.Cash.Proof.pre q27 1 q32
     have q37 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q35) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q36)
     have q38 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q31 q34 q37
     have q40 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (SlotList.size (Catalog.Fork.src f)) P.s.M (GoodFork.size (Feed.good h))
     have q41 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q42 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
     have q43 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q42) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
     have q44 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q5 q41) q43
     let q45 := RankCircuits.Cash.Proof.pre q27⁻¹ 1 RankCircuits.Cash.Proof.eps
     have q46 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q47 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 (q27⁻¹)) q46
     have q48 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q10) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q45)
     have q49 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q47 q48
     have q50 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q49 (prec_low P (Catalog.Fork.depth f - 1))
     have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
     have q52 := RankCircuits.Cash.Proof.preR q27 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q4 q45)
     have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q52 rfl
     let q54 := RankCircuits.Cash.Proof.pre q27 1 q45
     have q55 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q29) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q54)
     have q56 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q51 q53 q55
     have q57 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q50 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q26 rfl) q56
     have q58 := RankCircuits.Cash.Proof.preL q27 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q45)
     have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q58 rfl
     let q60 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q54
     have q61 := @RankCircuits.Cash.Proof.ajs ℝ q4 q60 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q62 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q27) (@RankCircuits.Cash.Proof.normAtom ℝ q4 (q27⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q26 rfl) q59 q61
     have q63 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
     have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q63 rfl
     have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q54) (@Eq.refl Bool true)
     have q66 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q60
     have q67 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q60 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q60 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q60) q64 q65 q66
     have q68 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q57 (RankCircuits.Cash.Proof.heqMul _ _ _ q62 q67) (@RankCircuits.Cash.Proof.right1 ℝ _ _ q60 _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ q60 _ _
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q54 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q27 _ _ _ 1 q7) (@Eq.refl Bool true)
     have q70 := @RankCircuits.Cash.Proof.preL ℝ _ q3 RankCircuits.Cash.Proof.eps q29 q29 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q29)
     have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q70 (@Eq.refl Bool true)
     let q72 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q36
     let q73 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q35
     have q74 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q69 q71 (@RankCircuits.Cash.Proof.ajs ℝ q4 q72 q73)
     have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q6) rfl
     have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q42) rfl
     have q77 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q75 q76 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q78 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q42)) (RankCircuits.Cash.Proof.node q73 q72)
     have q79 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q77 q74 q78
     have q80 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q44 q40) q68 q79
     have q83 := fun (q1 : ¬Nat.cast (SlotList.size (Catalog.Fork.src f)) * q2 ≤ q3 * q2) => have q16 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q15 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
       have q39 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q16 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q26 rfl) q38 :); have q81 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q39 q80
       (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ q73 q72 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q35 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q36 _ _ (@Eq.refl Bool true))
       (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); have q82 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q81 (RankCircuits.Cash.Proof.certify _ _ _ _ q44 q40)
       (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q41 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q42 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q82 :)
     exact Classical.byContradiction q83)

set_option maxHeartbeats 4000000 in
/-- Batch fine within new precision: use calmness on blueprint to bound loss. -/
theorem batch_fines (h : Feed C f) (b : Bool) (sf : x.Safe)
    (u : ℕ) (big : P.s.T ≤ u)
    (le : u * (P.s.T : ℝ) ≤ d) (low : u * (P.s.T : ℝ) ≤ P.s.H)
    (calm : Calm μ x (u * (P.s.T : ℝ)) (printBlock f b)) :
    x.w.fines (μ.portfolio f.input) b (2*u) ≤ P.precision f.depth := by
  let A := blueprint (μ.portfolio f.input) b
  have size : A.slots.size ≤ P.s.M := h.good.size
  have rich : x.w.Rich (u * (P.s.M : ℝ)^2) A.slots :=
    (r.fork h).mono (by (set_option backward.isDefEq.respectTransparency false in
                         let q2 : ℝ := Nat.cast P.s.M
                         let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                         have q4 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast u)
                         have q5 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                         have q6 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q5
                         let q7 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps
                         have q8 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7)
                         have q9 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q4 q6 q8
                         have q10 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q9 (@RankCircuits.Cash.Rules.natNonneg ℝ q3 u)
                         have q11 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                         have q12 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q11
                         have q13 := Grains.Proof.lower _ _ _ q12 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                         have q14 := Grains.Proof.lower _ _ _ q13 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                         have q15 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                         have q16 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                         have q17 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q14 q15) (Grains.Proof.head _ _ _ _ q16)
                         let q18 : ℝ := Nat.cast (Scale.T P.s)
                         have q19 := Grains.Proof.step _ _ _ q17 (@Grains.Proof.head q2 _ 1000000 _ (@Grains.Proof.tail _ q2 64 _ q16)) 0 1 _ 1 _ _ (Grains.Proof.nil q18) rfl
                         let q20 := RankCircuits.Cash.Proof.pre q18 1 RankCircuits.Cash.Proof.eps
                         have q21 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q14 q15) (Grains.Proof.head _ _ _ _ q16) 2 0 _ 999998 RankCircuits.Cash.Proof.eps q20 q19 rfl
                         let q22 := RankCircuits.Cash.Proof.pre q2 2 RankCircuits.Cash.Proof.eps
                         have q23 := Grains.Proof.step _ _ _ q14 q15 0 0 _ 63999872 q22 q20 q21 rfl
                         have q24 := Grains.Proof.step _ _ _ q13 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2047995904 q22 q20 q23 rfl
                         have q25 := Grains.Proof.step _ _ _ q12 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65535868928 q22 q20 q24 rfl
                         have q26 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 65535868928 q22 q20 q25 rfl
                         let q27 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q20
                         have q28 := Grains.Proof.repay 1000000 65535868928 13 q22 q20 (RankCircuits.Cash.Proof.node q27 (RankCircuits.Cash.Proof.leaf
                           ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q22)) (Grains.Proof.b_one 1000000 rfl) q26 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                         have q29 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                         have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                           (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q20) rfl
                         have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                           (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q22) rfl
                         let q32 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q22
                         have q33 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q20) q32
                         have q34 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q30 q31 q33
                         have q35 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q28 q29 q34
                         have q36 := Grains.Proof.lower _ _ _ q17 (@Grains.Proof.head q2 q18 1000000 _ (@Grains.Proof.tail _ q2 64 _ q16))
                         have q37 := Grains.Proof.pre_pos _ 1 _ q36 Grains.Proof.eps_pos
                         have q38 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q37 rfl
                         have q39 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q20 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                           (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                         have q40 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q39 (@RankCircuits.Cash.Proof.aj ℝ q3 q27 q32)
                         have q41 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q35 q38 q40
                         have q42 := RankCircuits.Cash.Proof.preR q18 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q7)
                         have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q42 rfl
                         have q44 := RankCircuits.Cash.Proof.preR q2 _ _ _ 2 (@RankCircuits.Cash.Proof.epsR ℝ q3 q7)
                         have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q44 rfl
                         let q46 := RankCircuits.Cash.Proof.pre q18 1 q7
                         have q47 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q46) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 2 q7))
                         have q48 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q43 q45 q47
                         have q49 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q10 q41 q48
                         have q50 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q51 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q4 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q18) q43
                         have q52 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q46)
                         have q53 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 d) (RankCircuits.Cash.Proof.normNeg _ _ _ q51 q50) q52
                         have q54 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q53 le
                         have q55 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                         have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q55) rfl
                         have q57 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q56
                         have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q44 rfl
                         have q59 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q4 q57 q58
                         have q60 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q61 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 d) q60
                         have q62 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q59 q61 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                         have q66 := fun (q1 : ¬Nat.cast u * q2 ^ 2 ≤ d) => have q63 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q62 (@RankCircuits.Cash.Proof.negLE ℝ _ _ d q1) :);
                           have q64 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q54 q63 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q60 (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
                           have q65 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q49 q64 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q50
                           (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q5) :); (RankCircuits.Cash.Proof.hfalse q65 :)
                         exact Classical.byContradiction q66))
  have loss := sf.loss A rich (show 2 ≤ 2*u by (set_option backward.isDefEq.respectTransparency false in
                                                let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                have q3 := @RankCircuits.Cash.Proof.sendCmp ℝ q2 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Scale.T P.s) u big
                                                have q4 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast u)
                                                have q5 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (Scale.T P.s))
                                                let q6 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (Scale.T P.s)) 1 RankCircuits.Cash.Proof.eps
                                                have q7 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                let q8 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps
                                                have q9 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                                                have q10 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q4 (RankCircuits.Cash.Proof.normNeg _ _ _ q5 q7) q9
                                                have q11 := Grains.Proof.pos (⟨2, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                                have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q8) rfl
                                                have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q6) rfl
                                                have q14 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q12 q13 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                have q15 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q10 q3) q11 q14
                                                have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q2 q8) rfl
                                                have q17 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 2) q4 q16
                                                have q18 := Eq.trans (@RankCircuits.Cash.Rules.castNatMul ℝ q2 2 u) q17
                                                have q19 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q8) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                have q20 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q18 (@RankCircuits.Cash.Proof.normOne ℝ q2) q19
                                                have q21 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q22 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q8 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                have q23 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                                have q24 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q21 q22 q23
                                                have q25 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast (2 * u)) RankCircuits.Cash.Proof.eps) _ _ q20 q24
                                                have q26 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q27 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q8)
                                                have q28 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 2) q25 (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q26 q27)
                                                have q31 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                have q32 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q31
                                                have q33 := Grains.Proof.lower _ _ _ q32 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                have q34 := Grains.Proof.lower _ _ _ q33 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                have q35 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                have q36 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                have q37 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q34 q35) (Grains.Proof.head _ _ _ _ q36)
                                                have q38 := Grains.Proof.step _ _ _ q37 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q36)) 0 1 _ 1 _ _ (Grains.Proof.nil (Nat.cast (Scale.T P.s))) rfl
                                                have q39 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q34 q35) (Grains.Proof.head _ _ _ _ q36) 0 0 _ 1000000 RankCircuits.Cash.Proof.eps q6 q38 rfl
                                                have q40 := Grains.Proof.step _ _ _ q34 q35 0 0 _ 64000000 RankCircuits.Cash.Proof.eps q6 q39 rfl
                                                have q41 := Grains.Proof.step _ _ _ q33 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                  (Scale.grain P.s))))) 0 0 _ 2048000000 RankCircuits.Cash.Proof.eps q6 q40 rfl
                                                have q42 := Grains.Proof.step _ _ _ q32 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                  (Scale.grain P.s)))) 0 0 _ 65536000000 RankCircuits.Cash.Proof.eps q6 q41 rfl
                                                have q43 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _
                                                  (@Scale.grain _))) 0 0 _ 65536000000 RankCircuits.Cash.Proof.eps q6 q42 rfl
                                                have q44 := Grains.Proof.repay 1000000 65536000000 13 RankCircuits.Cash.Proof.eps q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                  ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6))
                                                  (Grains.Proof.b_one 1000000 rfl) q43 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                have q45 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                have q46 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                                                have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                  (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) q46 rfl
                                                have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                  (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q6) rfl
                                                have q49 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                  ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q6)
                                                have q50 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q47 q48 q49
                                                have q51 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q44 q45 q50
                                                have q52 := Grains.Proof.lower _ _ _ q37 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q36))
                                                have q53 := Grains.Proof.pre_pos _ 1 _ q52 Grains.Proof.eps_pos
                                                have q54 := Grains.Proof.pos (⟨1999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q53 rfl
                                                have q55 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q6 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                  (⟨1999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨2, 0, 0⟩) rfl
                                                have q56 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q6)
                                                have q57 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q51 q54 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q55 q56)
                                                have q59 := fun (q1 : ¬2 ≤ 2 * u) => have q29 := (@RankCircuits.Cash.Proof.sendGap ℝ q2 ℕ (RankCircuits.Cash.embeddingNat ℝ) (2 * u) 2 rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                                  have q30 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q15 (RankCircuits.Cash.Proof.certify _ _ _ _ q28 q29) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
                                                  (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ q22 (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                  have q58 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q30 q57 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q21
                                                  (@RankCircuits.Cash.Proof.cLeaf ℝ _ q6 _ _ rfl) q23) :); (RankCircuits.Cash.Proof.hfalse q58 :)
                                                exact Classical.byContradiction q59))
    (by (set_option backward.isDefEq.respectTransparency false in
         let q2 : ℝ := Nat.cast (SlotList.size (Block.slots A))
         let q3 : ℝ := Nat.cast P.s.M
         let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
         have q5 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast u)
         have q6 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
         have q7 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q6
         let q8 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps
         have q9 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8)
         have q10 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q5 q7 q9
         have q11 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q10 (@RankCircuits.Cash.Rules.natNonneg ℝ q4 u)
         have q12 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
         have q13 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q12
         have q14 := Grains.Proof.lower _ _ _ q13 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
         have q15 := Grains.Proof.lower _ _ _ q14 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
         have q16 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
         have q17 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
         have q18 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q15 q16) (Grains.Proof.head _ _ _ _ q17) 0 1 _ 1 _ _ (Grains.Proof.nil q3) rfl
         let q19 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
         have q20 := Grains.Proof.step _ _ _ q15 q16 0 0 _ 64 RankCircuits.Cash.Proof.eps q19 q18 rfl
         have q21 := Grains.Proof.step _ _ _ q14 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2048 RankCircuits.Cash.Proof.eps q19 q20 rfl
         have q22 := Grains.Proof.step _ _ _ q13 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65536 RankCircuits.Cash.Proof.eps q19 q21 rfl
         have q23 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 65536 RankCircuits.Cash.Proof.eps q19 q22 rfl
         let q24 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q19
         have q25 := Grains.Proof.repay 1000000 65536 13 RankCircuits.Cash.Proof.eps q19 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
           ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q24) (Grains.Proof.b_one 1000000 rfl) q23 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
         have q26 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
         have q27 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
         have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
           (⟨0, 2, 0⟩) q27 rfl
         have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
           (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q19) rfl
         have q30 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
           ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q19)
         have q31 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q28 q29 q30
         have q32 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q25 q26 q31
         have q33 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q15 q16) (Grains.Proof.head _ _ _ _ q17)
         have q34 := Grains.Proof.pre_pos _ 1 _ q33 Grains.Proof.eps_pos
         have q35 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q34 rfl
         have q36 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q24
         have q37 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q19 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
           (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
         have q38 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q32 q35 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q37 q36)
         have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q8) rfl
         have q40 := RankCircuits.Cash.Proof.preR q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q4 q8)
         have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
         let q42 := RankCircuits.Cash.Proof.pre q3 1 q8
         let q43 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q42
         have q44 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q8) q43
         have q45 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q39 q41 q44
         have q46 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q11 q38 q45
         have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q8) rfl
         have q48 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 2) q5 q47
         have q49 := Eq.trans (@RankCircuits.Cash.Rules.castNatMul ℝ q4 2 u) q48
         let q50 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
         have q51 := RankCircuits.Cash.Proof.preL (Nat.cast u) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q50)
         have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q51 rfl
         have q53 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q49 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q52
         have q54 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3)
         have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q27) rfl
         have q56 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q54 q55
         have q57 := RankCircuits.Cash.Proof.preR q3 _ _ _ 2 (@RankCircuits.Cash.Proof.epsR ℝ q4 q8)
         have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 rfl
         have q59 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q5 q56 q58
         let q60 := RankCircuits.Cash.Proof.pre q3 2 q8
         have q61 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q62 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q53 (RankCircuits.Cash.Proof.normNeg _ _ _ q59 q61) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
         have q64 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (SlotList.size (Block.slots A)) P.s.M size
         have q65 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q66 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q65
         have q67 := @RankCircuits.Cash.Proof.ajs ℝ q4 q24 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q50)
         have q68 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) q66 q67
         have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q51 rfl
         let q70 := RankCircuits.Cash.Proof.pre (Nat.cast u) 1 q50
         have q71 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q70) q43
         have q72 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q69 q41 q71
         have q73 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q11 (RankCircuits.Cash.Proof.certify _ _ _ _ q68 q64) q72
         have q74 := Grains.Proof.pos (⟨2, 0, 0⟩) _ Grains.Proof.eps_pos rfl
         have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q42) (@Eq.refl Bool true)
         have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q70) (@Eq.refl Bool true)
         let q77 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q42
         have q78 := @RankCircuits.Cash.Proof.aj ℝ q4 q77 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q70)
         have q79 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q75 q76 q78
         have q80 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q73 q74 q79
         have q82 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q8)
         have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q82 rfl
         have q84 := RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q8)
         have q85 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q84 rfl
         have q86 := @RankCircuits.Cash.Proof.ajs ℝ q4 q77 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q60)
         have q87 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q83 q85 q86
         have q90 := fun (q1 : ¬Nat.cast (2 * u) * q2 ≤ Nat.cast u * q3 ^ 2) => have q63 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q62 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
           have q81 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q63 q80 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ q77 _ (@RankCircuits.Cash.Proof.right1 ℝ _ q77 _ _ _ q77
           (@RankCircuits.Cash.Proof.cLeaf ℝ _ q70 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q77)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q77)) :); have q88 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _
           (Grains.Proof.pos (⟨1, 0, 0⟩) _ q34 rfl) q81 q87 :); have q89 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q46 q88 (@RankCircuits.Cash.Proof.both ℝ _ _ q43 _ _ _ _ _
           (@RankCircuits.Cash.Proof.cLeaf ℝ _ q8 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q42 _ _ (@Eq.refl Bool true)) q6) :); (RankCircuits.Cash.Proof.hfalse q89 :)
         exact Classical.byContradiction q90)) (by (set_option backward.isDefEq.respectTransparency false in
                                                    let q2 : ℝ := Nat.cast P.s.M
                                                    let q3 : ℝ := Nat.cast (Scale.T P.s)
                                                    let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                    have q5 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast u)
                                                    have q6 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                                                    have q7 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q6
                                                    let q8 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps
                                                    have q9 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8)
                                                    have q10 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q5 q7 q9
                                                    have q11 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q10 (@RankCircuits.Cash.Rules.natNonneg ℝ q4 u)
                                                    have q12 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                    have q13 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q12
                                                    have q14 := Grains.Proof.lower _ _ _ q13 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                    have q15 := Grains.Proof.lower _ _ _ q14 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                    have q16 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                    have q17 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                    have q18 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q15 q16) (Grains.Proof.head _ _ _ _ q17)
                                                    have q19 := Grains.Proof.step _ _ _ q18 (@Grains.Proof.head q2 q3 1000000 _ (@Grains.Proof.tail _ q2 64 _ q17)) 0 1 _ 1 _ _ (Grains.Proof.nil q3) rfl
                                                    let q20 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
                                                    have q21 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q15 q16) (Grains.Proof.head _ _ _ _ q17) 7 0 _ 999993 RankCircuits.Cash.Proof.eps q20 q19 rfl
                                                    let q22 := RankCircuits.Cash.Proof.pre q2 7 RankCircuits.Cash.Proof.eps
                                                    have q23 := Grains.Proof.step _ _ _ q15 q16 0 0 _ 63999552 q22 q20 q21 rfl
                                                    have q24 := Grains.Proof.step _ _ _ q14 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                      (Scale.grain P.s))))) 0 0 _ 2047985664 q22 q20 q23 rfl
                                                    have q25 := Grains.Proof.step _ _ _ q13 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65535541248 q22 q20 q24 rfl
                                                    have q26 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 65535541248 q22 q20 q25 rfl
                                                    let q27 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q20
                                                    have q28 := Grains.Proof.repay 1000000 65535541248 13 q22 q20 (RankCircuits.Cash.Proof.node q27 (RankCircuits.Cash.Proof.leaf
                                                      ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q22)) (Grains.Proof.b_one 1000000 rfl) q26 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                    have q29 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                    have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                      (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q20) rfl
                                                    have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                      (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q22) rfl
                                                    let q32 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q22
                                                    have q33 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q20) q32
                                                    have q34 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q30 q31 q33
                                                    have q35 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q28 q29 q34
                                                    have q36 := Grains.Proof.lower _ _ _ q18 (@Grains.Proof.head q2 q3 1000000 _ (@Grains.Proof.tail _ q2 64 _ q17))
                                                    have q37 := Grains.Proof.pre_pos _ 1 _ q36 Grains.Proof.eps_pos
                                                    have q38 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q37 rfl
                                                    have q39 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q20 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                      (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                                    have q40 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q39 (@RankCircuits.Cash.Proof.aj ℝ q4 q27 q32)
                                                    have q41 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q35 q38 q40
                                                    have q42 := RankCircuits.Cash.Proof.preR q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q4 q8)
                                                    have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q42 rfl
                                                    have q44 := RankCircuits.Cash.Proof.preR q2 _ _ _ 7 (@RankCircuits.Cash.Proof.epsR ℝ q4 q8)
                                                    have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q44 rfl
                                                    let q46 := RankCircuits.Cash.Proof.pre q3 1 q8
                                                    let q47 := RankCircuits.Cash.Proof.pre q2 7 q8
                                                    have q48 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q46) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q47)
                                                    have q49 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q43 q45 q48
                                                    have q50 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q11 q41 q49
                                                    have q51 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                                    have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q51) rfl
                                                    have q53 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q52
                                                    have q54 := RankCircuits.Cash.Proof.preR q2 _ _ _ 2 (@RankCircuits.Cash.Proof.epsR ℝ q4 q8)
                                                    have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
                                                    have q56 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q5 q53 q55
                                                    have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 1 q51) rfl
                                                    have q58 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q2 2 _ _ q53 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                      (@RankCircuits.Cash.Proof.preB ℝ _ q2 _ _ _ 2 2 q51) rfl)) (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q57
                                                    have q59 := RankCircuits.Cash.Proof.preB q2 _ _ _ 2 5 (@RankCircuits.Cash.Proof.epsR ℝ q4 q8)
                                                    have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q59 rfl
                                                    have q61 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q56 q58 q60
                                                    have q62 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q63 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q5 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) q43
                                                    have q64 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q47) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q46)
                                                    have q65 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q61 (RankCircuits.Cash.Proof.normNeg _ _ _ q63 q62) q64
                                                    have q68 := fun (q1 : ¬Nat.cast u * q2 ^ 2 * q2 ^ 5 ≤ Nat.cast u * q3) => have q66 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q65
                                                      (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q67 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q50 q66
                                                      (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q62 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q47 _ _ rfl) q6) :); (RankCircuits.Cash.Proof.hfalse q67 :)
                                                    exact Classical.byContradiction q68)) low (fun y e =>
      calm (x.below_refl.mono (by (set_option backward.isDefEq.respectTransparency false in
                                   let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                   have q3 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast u)
                                   have q4 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                   have q5 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q4
                                   have q6 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps))
                                   have q7 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q3 q5 q6
                                   have q8 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q7 (@RankCircuits.Cash.Rules.natNonneg ℝ q2 u)
                                   have q9 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                   have q10 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q9
                                   have q11 := Grains.Proof.lower _ _ _ q10 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                   have q12 := Grains.Proof.lower _ _ _ q11 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                   have q13 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                   have q14 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                   have q15 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q12 q13) (Grains.Proof.head _ _ _ _ q14)
                                   have q16 := Grains.Proof.lower _ _ _ q15 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q14))
                                   have q17 := Grains.Proof.pre_pos _ 1 _ q16 Grains.Proof.eps_pos
                                   have q18 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (Scale.T P.s))
                                   have q19 := @RankCircuits.Cash.Proof.epsR ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps)
                                   have q20 := RankCircuits.Cash.Proof.preR (Nat.cast (Scale.T P.s)) _ _ _ 1 q19
                                   have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
                                   have q22 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q3 q18 q21
                                   have q23 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast (Scale.T P.s)) 1 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q24 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q22 q23) (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                   have q26 := @RankCircuits.Cash.Proof.epsL ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps)
                                   have q27 := RankCircuits.Cash.Proof.preL (Nat.cast (Scale.T P.s)) _ _ _ 1 q26
                                   have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q27 rfl
                                   have q30 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q32 := fun (q1 : @Not (@LE.le ℝ _ 0 (Nat.cast u * Nat.cast (Scale.T P.s)))) => have q25 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q24
                                     (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q29 := (Grains.Proof.reduce _ _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q17 rfl) q25 q28 :);
                                     have q31 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q8 q29 q30 :); (RankCircuits.Cash.Proof.hfalse q31 :)
                                   exact Classical.byContradiction q32))) e)
  have depth := P.prec_succ (f.depth-1)
  rw [Nat.sub_add_cancel (show 1 ≤ f.depth by unfold Catalog.Fork.depth; omega)] at depth
  unfold Wallet.fines
  dsimp only [A] at loss
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℝ := Nat.cast P.s.G
   let q3 := Wallet.loss x.w (blueprint (Mask.portfolio μ (Catalog.Fork.input f)) b) (2 * u)
   let q4 := we (Mask.portfolio μ (Catalog.Fork.input f))
   let q5 := q2 * (q3 + q4 + Scale.dust P.s)
   have q6 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q7 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q6
   have q8 := Grains.Proof.lower _ _ _ q7 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q9 := Grains.Proof.lower _ _ _ q8 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q10 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q11 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q12 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q9 q10) (Grains.Proof.head _ _ _ _ q11)
   have q13 := Grains.Proof.lower _ _ _ q12 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail q2 _ 64 _ q11))
   have q14 := Grains.Proof.lower _ _ _ q13 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail q2 _ 64 _ q11)))
   have q15 := Grains.Proof.pre_pos _ 1 _ q14 Grains.Proof.eps_pos
   have q16 := Grains.Proof.pos (⟨1, 0, 0⟩) _ (Grains.Proof.pre_pos _ 3 _ q12 q15) rfl
   let q17 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q18 := Catalog.Fork.depth f - 1
   have q19 := @RankCircuits.Cash.Proof.normAtom ℝ q17 (precision P q18)
   let q20 : ℝ := Nat.cast (Scale.F P.s)
   let q21 := RankCircuits.Cash.Proof.pre q20⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q22 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q23 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.invOther ℝ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q22
   let q24 := RankCircuits.Cash.Proof.pre (precision P q18) 1 RankCircuits.Cash.Proof.eps
   have q25 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q24) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q21)
   have q26 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q19 q23 q25
   have q27 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q26 (prec_low P q18)
   have q28 := @RankCircuits.Cash.Proof.preR ℝ _ q20 q24 RankCircuits.Cash.Proof.eps q24 1 (@RankCircuits.Cash.Proof.epsR ℝ q17 q24)
   have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 (@Eq.refl Bool true)
   have q30 := RankCircuits.Cash.Proof.preR q20 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q17 q21)
   have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q30 rfl
   let q32 := RankCircuits.Cash.Proof.pre q20 1 q24
   let q33 := RankCircuits.Cash.Proof.pre q20 1 q21
   have q34 := @RankCircuits.Cash.Proof.ajs ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q32) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q33)
   have q35 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q29 q31 q34
   have q36 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q27 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q15 rfl) q35
   have q37 := RankCircuits.Cash.Proof.preL q20 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q17 q21)
   have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
   let q39 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q33
   have q40 := @RankCircuits.Cash.Proof.ajs ℝ q17 q39 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q41 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q17 q20) (@RankCircuits.Cash.Proof.normAtom ℝ q17 (q20⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q15 rfl) q38 q40
   have q42 := @RankCircuits.Cash.Proof.epsL ℝ q17 RankCircuits.Cash.Proof.eps
   have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q42 rfl
   have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q17 q33) (@Eq.refl Bool true)
   have q45 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q39
   have q46 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q39 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q39 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q39) q43 q44 q45
   have q47 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q36 (RankCircuits.Cash.Proof.heqMul _ _ _ q41 q46) (@RankCircuits.Cash.Proof.right1 ℝ _ _ q39 _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ q39 _ _
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q33 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q48 := Grains.Proof.pre_pos _ 4 _ q12 Grains.Proof.eps_pos
   let q49 : ℝ := Nat.cast P.s.M
   have q50 := @RankCircuits.Cash.Proof.epsL ℝ q17 (RankCircuits.Cash.Proof.pre q49 4 RankCircuits.Cash.Proof.eps)
   have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q50 rfl
   have q52 := @RankCircuits.Cash.Proof.preR ℝ _ q49 q32 RankCircuits.Cash.Proof.eps q32 4 (@RankCircuits.Cash.Proof.epsR ℝ q17 q32)
   have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q52 (@Eq.refl Bool true)
   let q54 := RankCircuits.Cash.Proof.pre q49 4 q32
   have q55 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q49 4 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q54)
   have q56 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q51 q53 q55
   have q57 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q47 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q48 rfl) q56
   have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q49 _ _ _ 2 2 q42) rfl
   have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q49 _ _ _ 1 1 q42) rfl
   have q60 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q49 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q49)) q59
   have q61 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q60 q58
   have q62 := RankCircuits.Cash.Proof.preR q49 _ _ _ 4 (@RankCircuits.Cash.Proof.epsR ℝ q17 q24)
   have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q62 rfl
   have q64 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q19 q61 q63
   have q65 := @RankCircuits.Cash.Proof.normAtom ℝ q17 (precision P (Catalog.Fork.depth f))
   let q66 := RankCircuits.Cash.Proof.pre (precision P (Catalog.Fork.depth f)) 1 RankCircuits.Cash.Proof.eps
   have q67 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q68 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q49 4 q24)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q66)
   have q69 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q64 (RankCircuits.Cash.Proof.normNeg _ _ _ q65 q67) q68
   have q70 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q69 depth
   have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q49 _ _ _ 4 q28) rfl
   have q72 := RankCircuits.Cash.Proof.preR q20 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q17 q66)
   have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q72 rfl
   have q74 := @RankCircuits.Cash.Proof.ajs ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q54) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q20 1 q66))
   have q75 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q71 q73 q74
   have q76 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q57 (RankCircuits.Cash.Proof.heqMul _ _ _ q70 q75) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q54 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q77 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ q20 1000000 _ (@Grains.Proof.tail q49 _ 1000000 _ (@Grains.Proof.tail q2 q49 64 _ q11)))
   have q78 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ q20 1000000 _ (@Grains.Proof.tail q49 _ 1000000 _ (@Grains.Proof.tail q2 q49 64 _ q11)))
   let q79 := Scale.H P.s
   have q80 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q14 q77) (Grains.Proof.head _ _ _ _ q78) 1 1 _ 0 _ _ (Grains.Proof.nil q79) rfl
   let q81 := RankCircuits.Cash.Proof.pre q79 1 RankCircuits.Cash.Proof.eps
   have q82 := Grains.Proof.step _ _ _ q14 q77 0 0 _ 0 q81 q81 q80 rfl
   have q83 := Grains.Proof.step _ _ _ q13 (@Grains.Proof.head _ q20 1000000 _ (@Grains.Proof.tail q49 _ 1000000 _ (@Grains.Proof.tail q2 q49 64 _ q11))) 1 1 _ 0 q81 q81 q82 rfl
   let q84 := RankCircuits.Cash.Proof.pre q20 1 q81
   have q85 := Grains.Proof.step _ _ _ q12 (@Grains.Proof.head q49 _ 1000000 _ (@Grains.Proof.tail q2 q49 64 _ q11)) 0 0 _ 0 q84 q84 q83 rfl
   have q86 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q9 q10) (Grains.Proof.head _ _ _ _ q11) 0 3 _ 3 q84 q84 q85 rfl
   let q87 := RankCircuits.Cash.Proof.pre q49 3 q84
   have q88 := Grains.Proof.step _ _ _ q9 q10 1 0 _ 191 q84 q87 q86 rfl
   let q89 := RankCircuits.Cash.Proof.pre q2 1 q84
   have q90 := Grains.Proof.step _ _ _ q8 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 6112 q89 q87 q88 rfl
   have q91 := Grains.Proof.step _ _ _ q7 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 195584 q89 q87 q90 rfl
   have q92 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q6 0 0 _ 195584 q89 q87 q91 rfl
   let q93 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q87
   have q94 := Grains.Proof.repay 1000000 195584 13 q89 q87 (RankCircuits.Cash.Proof.node q93 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q89))
     (Grains.Proof.b_one 1000000 rfl) q92 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q95 := @RankCircuits.Cash.Proof.hpos ℝ q17 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (@RankCircuits.Cash.Proof.epsR ℝ q17 q87) rfl
   have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q17 q89) rfl
   let q98 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q89
   have q99 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q87) q98
   have q100 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q96 q97 q99
   have q101 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q94 q95 q100
   have q102 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q14 q77) (Grains.Proof.head _ _ _ _ q78)
   have q103 := Grains.Proof.pre_pos _ 1 _ q102 Grains.Proof.eps_pos
   have q104 := Grains.Proof.pre_pos _ 3 _ q12 (Grains.Proof.pre_pos _ 1 _ q14 q103)
   have q105 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q104 rfl
   have q106 := @RankCircuits.Cash.Proof.aLeaf ℝ q17 q87 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q107 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q106 (@RankCircuits.Cash.Proof.aj ℝ q17 q93 q98)
   have q108 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q101 q105 q107
   have q109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q2 _ q84 _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ q49 _ q84 q84 4 (@RankCircuits.Cash.Proof.epsL ℝ _ q84))) rfl
   have q110 := RankCircuits.Cash.Proof.preB q49 _ _ _ 4 3 (@RankCircuits.Cash.Proof.epsL ℝ q17 q84)
   have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q110 rfl
   let q112 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q49 7 q84)
   let q113 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q49 4 q84))
   have q114 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q111 q109 (@RankCircuits.Cash.Proof.aj ℝ q17 q112 q113)
   have q115 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q49 _ q84 _ 3 (@RankCircuits.Cash.Proof.preB ℝ _ q20 q66 q81 _ 1 1 (@RankCircuits.Cash.Proof.preR ℝ _ q79 q66 _ q66 1
     (@RankCircuits.Cash.Proof.epsR ℝ q17 q66)))) rfl
   have q116 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q2 _ q84 _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q20 q66 q81 _ 1 1 (@RankCircuits.Cash.Proof.preR ℝ _ q79 q66 _ q66 1
     (@RankCircuits.Cash.Proof.epsR ℝ q17 q66)))) rfl
   have q117 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q115 q116 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q118 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q114 q117 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q119 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q76 q108 q118
   let q120 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
   have q121 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q17 q120)
   have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q121 (@Eq.refl Bool true)
   let q123 := RankCircuits.Cash.Proof.pre q79⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q124 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q17 q123)
   have q125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q124 rfl
   let q126 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 q120)
   let q127 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 q123)
   have q128 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q122 q125 (@RankCircuits.Cash.Proof.aj ℝ q17 q126 q127)
   let q129 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
   have q130 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q17 q129)
   have q131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q130 (@Eq.refl Bool true)
   have q132 := @RankCircuits.Cash.Proof.ajs ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 q129)) (RankCircuits.Cash.Proof.node q126 q127)
   have q133 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q131 q128 q132
   have q134 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q17 q2) (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ q3 q4 _ _ _
     (@RankCircuits.Cash.Proof.normAtom ℝ _ q3) (@RankCircuits.Cash.Proof.normAtom ℝ _ q4) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))) q133
   have q135 := RankCircuits.Cash.Proof.normSub q5 _ _ _ _ q134 (RankCircuits.Cash.Proof.normNeg _ _ _ q65 q67) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q126 q127 _ _ _
     (@RankCircuits.Cash.Proof.ajs ℝ _ q127 _) (@RankCircuits.Cash.Proof.aj ℝ _ q126 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q137 := @RankCircuits.Cash.Proof.preR ℝ _ q79 q120 RankCircuits.Cash.Proof.eps q120 1 (@RankCircuits.Cash.Proof.epsR ℝ q17 q120)
   let q138 := RankCircuits.Cash.Proof.pre q79 1 q120
   have q139 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q120 q81 q138 1 q137
   have q140 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q139 (@Eq.refl Bool true)
   have q141 := RankCircuits.Cash.Proof.preR q79 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q17 q123)
   have q142 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q141) (@Eq.refl Bool true)
   have q143 := RankCircuits.Cash.Proof.preR q79 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q17 q66)
   have q144 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q143 rfl
   let q145 := RankCircuits.Cash.Proof.pre q79 1 q66
   let q146 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q145
   let q147 := RankCircuits.Cash.Proof.pre q79 1 q123
   let q148 := RankCircuits.Cash.Proof.pre q2 1 q147
   have q149 := @RankCircuits.Cash.Proof.ajs ℝ q17 q146 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q148)
   have q150 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q144 q142 q149
   have q151 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q140 q150 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q152 := @RankCircuits.Cash.Proof.preR ℝ _ q79 q129 RankCircuits.Cash.Proof.eps q129 1 (@RankCircuits.Cash.Proof.epsR ℝ q17 q129)
   let q153 := RankCircuits.Cash.Proof.pre q79 1 q129
   have q154 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q129 q81 q153 1 q152
   have q155 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q154 (@Eq.refl Bool true)
   have q156 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q151 q155 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q158 := @RankCircuits.Cash.Proof.epsL ℝ q17 (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)
   have q159 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q158 rfl
   have q160 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q147 RankCircuits.Cash.Proof.eps q147 1 (@RankCircuits.Cash.Proof.epsR ℝ q17 q147)
   have q161 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q160 (@Eq.refl Bool true)
   let q162 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)
   have q163 := @RankCircuits.Cash.Proof.ajs ℝ q17 q162 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q148)
   have q164 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q159 q161 q163
   have q165 := RankCircuits.Cash.Proof.preL q79 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q17 q123)
   have q166 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q165 rfl
   have q167 := @RankCircuits.Cash.Proof.ajs ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q147) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q168 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q17 q79) (@RankCircuits.Cash.Proof.normAtom ℝ q17 (q79⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q103 rfl) q166 q167
   have q169 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q148 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q170 := RankCircuits.Cash.Proof.node q162 q146
   have q171 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q169 (@RankCircuits.Cash.Proof.ajs ℝ q17 q146 q162) (@RankCircuits.Cash.Proof.azl ℝ q17 q170)
   let q172 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 q138)
   have q173 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q171 (@RankCircuits.Cash.Proof.aj ℝ q17 q172 q170)
   have q174 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 q153)) (RankCircuits.Cash.Proof.node q172 q170)
   have q175 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q173 q174
   have q177 := @RankCircuits.Cash.Proof.preR ℝ _ q20 q153 RankCircuits.Cash.Proof.eps q153 1 (@RankCircuits.Cash.Proof.epsR ℝ q17 q153)
   let q178 := RankCircuits.Cash.Proof.pre q20 1 RankCircuits.Cash.Proof.eps
   let q179 := RankCircuits.Cash.Proof.pre q20 1 q153
   have q180 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q153 q178 q179 1 q177
   have q181 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q180 (@Eq.refl Bool true)
   have q182 := @RankCircuits.Cash.Proof.preR ℝ _ q20 q138 RankCircuits.Cash.Proof.eps q138 1 (@RankCircuits.Cash.Proof.epsR ℝ q17 q138)
   let q183 := RankCircuits.Cash.Proof.pre q20 1 q138
   have q184 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q138 q178 q183 1 q182
   have q185 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q184 (@Eq.refl Bool true)
   have q186 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q17 q178)
   have q187 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q186 rfl
   have q188 := @RankCircuits.Cash.Proof.preR ℝ _ q20 q145 RankCircuits.Cash.Proof.eps q145 1 (@RankCircuits.Cash.Proof.epsR ℝ q17 q145)
   have q189 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q188 (@Eq.refl Bool true)
   let q190 := RankCircuits.Cash.Proof.pre q2 1 q178
   let q191 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q190
   let q192 := RankCircuits.Cash.Proof.pre q20 1 q145
   let q193 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q192
   have q194 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q187 q189 (@RankCircuits.Cash.Proof.ajs ℝ q17 q191 q193)
   have q195 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q185 q194 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q196 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q181 q195 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q198 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q199 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q17 q21) rfl
   have q200 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q17 2) (@RankCircuits.Cash.Proof.normAtom ℝ q17 (q20⁻¹)) q199
   have q201 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q17 2 q20) q200
   have q202 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q120 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q203 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q120
   have q204 := @RankCircuits.Cash.Proof.normNeg ℝ _ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q120) q203 (@RankCircuits.Cash.Proof.normAtom ℝ q17 q3) q202
   have q205 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q21) q203
   have q206 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q201 q204 q205
   have q207 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q206 loss
   have q208 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q30 rfl
   have q209 := RankCircuits.Cash.Proof.preR q20 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q17 q120)
   have q210 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q209 rfl
   let q211 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q20 1 q120)
   have q212 := @RankCircuits.Cash.Proof.ajs ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q33) q211
   have q213 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q208 q210 q212
   have q214 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q207 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q15 rfl) q213
   have q215 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) q42 rfl
   have q216 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q17 q33) rfl
   have q217 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q33)
   have q218 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q215 q216 q217
   have q219 := @RankCircuits.Cash.Proof.ajs ℝ q17 q211 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q220 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q33 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q221 := @RankCircuits.Cash.Proof.azr ℝ q17 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q211)
   have q222 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q219 q220 q221
   have q223 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q214 (RankCircuits.Cash.Proof.heqMul _ _ _ q41 q218) q222
   let q224 := RankCircuits.Cash.Proof.pre q2 1 q81
   have q225 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q17 q224) (@Eq.refl Bool true)
   have q226 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q2 _ q81 q183 1 (@RankCircuits.Cash.Proof.preL ℝ _ q20 q120 q81 q138 1 q137)) rfl
   let q227 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q224
   let q228 := RankCircuits.Cash.Proof.pre q2 1 q183
   let q229 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q228
   have q230 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q225 q226 (@RankCircuits.Cash.Proof.ajs ℝ q17 q227 q229)
   have q231 := Grains.Proof.pre_pos _ 1 _ (Grains.Proof.lower _ _ _ q9 q10) q103
   have q232 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q223 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q231 rfl) q230
   have q233 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q228 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q234 := @RankCircuits.Cash.Proof.right0 ℝ _ q229 q227 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q228) RankCircuits.Cash.Proof.z q227 q233 (@RankCircuits.Cash.Proof.azl ℝ q17 q227)
   let q235 := RankCircuits.Cash.Proof.node q193 q191
   have q236 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q234 (@RankCircuits.Cash.Proof.aj ℝ q17 q227 q235)
   have q237 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.node q227 q235) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 q179))
   have q238 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q236 q237
   have q240 := Grains.Proof.pre_pos _ 3 _ q12 Grains.Proof.eps_pos
   have q241 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q2 q81 _ _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q49 q81 _ q81 3 (@RankCircuits.Cash.Proof.epsR ℝ _ q81))) rfl
   have q242 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q2 q178 _ _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q49 q178 _ q178 3 (@RankCircuits.Cash.Proof.epsR ℝ _ q178))) rfl
   have q243 := @RankCircuits.Cash.Proof.preR ℝ _ q49 q192 RankCircuits.Cash.Proof.eps q192 3 (@RankCircuits.Cash.Proof.epsR ℝ q17 q192)
   have q244 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q243 (@Eq.refl Bool true)
   have q245 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q49 3 q192)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1
     (RankCircuits.Cash.Proof.pre q49 3 q178)))
   have q246 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q244 q242 q245
   have q247 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q241 q246 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q248 := @RankCircuits.Cash.Proof.preR ℝ _ q49 q179 RankCircuits.Cash.Proof.eps q179 3 (@RankCircuits.Cash.Proof.epsR ℝ q17 q179)
   let q249 := RankCircuits.Cash.Proof.pre q49 3 q179
   have q250 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q179 (RankCircuits.Cash.Proof.pre q49 3 RankCircuits.Cash.Proof.eps) q249 1 q248
   have q251 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q250 (@Eq.refl Bool true)
   have q252 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q247 q251 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q254 := Grains.Proof.pre_pos _ 1 _ q12 Grains.Proof.eps_pos
   have q255 := @RankCircuits.Cash.Proof.preL ℝ _ q49 RankCircuits.Cash.Proof.eps q24 q24 1 (@RankCircuits.Cash.Proof.epsL ℝ q17 q24)
   have q256 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q255 (@Eq.refl Bool true)
   have q257 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q17 q49) q19 q256
   have q258 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q129 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q259 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q129
   have q260 := @RankCircuits.Cash.Proof.normNeg ℝ _ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q129) q259 (@RankCircuits.Cash.Proof.normAtom ℝ q17 q4) q258
   have q261 := @RankCircuits.Cash.Proof.ajs ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q49 1 q24)) q259
   have q262 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q257 q260 q261
   have q263 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q262 (fork_err r h)
   have q264 := RankCircuits.Cash.Proof.preR q49 _ _ _ 4 (@RankCircuits.Cash.Proof.epsR ℝ q17 q129)
   have q265 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q264 rfl
   have q266 := RankCircuits.Cash.Proof.preB q49 _ _ _ 1 4 (@RankCircuits.Cash.Proof.epsR ℝ q17 q24)
   have q267 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q266 rfl
   let q268 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q49 4 q129)
   let q269 := RankCircuits.Cash.Proof.pre q49 5 q24
   have q270 := @RankCircuits.Cash.Proof.aj ℝ q17 q268 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q269)
   have q271 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q265 q267 q270
   have q272 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q263 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q48 rfl) q271
   have q273 := RankCircuits.Cash.Proof.preB q49 _ _ _ 4 1 (@RankCircuits.Cash.Proof.epsR ℝ q17 q24)
   have q274 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q273 rfl
   have q275 := RankCircuits.Cash.Proof.preR q49 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q17 q66)
   have q276 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q275 rfl
   let q277 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q49 1 q66)
   have q278 := @RankCircuits.Cash.Proof.ajs ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q269) q277
   have q279 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q274 q276 q278
   have q280 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q272 (RankCircuits.Cash.Proof.heqMul _ _ _ q70 q279) (@RankCircuits.Cash.Proof.left1 ℝ _ q268 _ _ q277 _
     (@RankCircuits.Cash.Proof.right1 ℝ _ q277 _ _ _ q277 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q269 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q277)) (@RankCircuits.Cash.Proof.aj ℝ _ q268 q277))
   have q281 := RankCircuits.Cash.Proof.preL q49 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q17 q66)
   have q282 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q281 rfl
   have q283 := RankCircuits.Cash.Proof.preB q49 _ _ _ 1 3 (@RankCircuits.Cash.Proof.epsL ℝ q17 q129)
   have q284 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q283 rfl
   have q285 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q282 q284 (@RankCircuits.Cash.Proof.ajs ℝ q17 q277 q268)
   have q286 := Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.ge _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q254 rfl) q280 q285
   have q287 := Grains.Proof.pre_pos _ 1 _ (Grains.Proof.lower _ _ _ q9 q10) (Grains.Proof.pre_pos _ 1 _ q14 q103)
   have q288 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q2 _ q84 q249 1 (@RankCircuits.Cash.Proof.preL ℝ _ q49 q129 q84 q179 3
     (@RankCircuits.Cash.Proof.preR ℝ _ q20 q129 q81 q153 1 q152))) rfl
   have q289 := RankCircuits.Cash.Proof.preR q2 _ _ _ 1 (RankCircuits.Cash.Proof.preR q20 _ _ _ 1 q143)
   have q290 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q289 rfl
   have q291 := @RankCircuits.Cash.Proof.ajs ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 q192)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 q249))
   have q292 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q290 q288 q291
   have q293 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q286 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q287 rfl) q292
   have q295 := RankCircuits.Cash.Proof.preR q20 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q17 q81)
   have q296 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (RankCircuits.Cash.Proof.preL q49 _ _ _ 3 q295)
   have q297 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q296 rfl
   have q298 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q2 q192 q178 _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q20 q145 _ q145 1 1
     (@RankCircuits.Cash.Proof.epsR ℝ q17 q145))) rfl
   let q299 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 q87)
   let q300 := RankCircuits.Cash.Proof.pre q20 2 q145
   let q301 := RankCircuits.Cash.Proof.pre q2 1 q300
   let q302 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q301
   have q303 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q297 q298 (@RankCircuits.Cash.Proof.aj ℝ q17 q299 q302)
   have q304 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q2 _ q178 _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ q49 q178 q178 _ 3
     (@RankCircuits.Cash.Proof.preB ℝ _ q20 _ _ _ 1 1 q42))) rfl
   have q305 := RankCircuits.Cash.Proof.preB q20 _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsR ℝ q17 q145)
   have q306 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q49 _ _ _ 3 q305) rfl
   let q307 := RankCircuits.Cash.Proof.pre q49 3 q300
   let q308 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q307
   let q309 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q49 3 (RankCircuits.Cash.Proof.pre q20 2 RankCircuits.Cash.Proof.eps)))
   have q310 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q306 q304 (@RankCircuits.Cash.Proof.ajs ℝ q17 q308 q309)
   have q311 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q303 q310 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q313 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q301 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q314 := @RankCircuits.Cash.Proof.right1 ℝ _ q299 q302 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q301) RankCircuits.Cash.Proof.z q299 q313 (@RankCircuits.Cash.Proof.azr ℝ q17 q299)
   have q315 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q307 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q316 := @RankCircuits.Cash.Proof.right1 ℝ _ q309 q308 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q307) RankCircuits.Cash.Proof.z q309 q315 (@RankCircuits.Cash.Proof.azr ℝ q17 q309)
   have q317 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q314 q316 (@RankCircuits.Cash.Proof.aj ℝ q17 q299 q309)
   have q318 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.node q299 q309) (RankCircuits.Cash.Proof.node q112 q113)
   have q319 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q317 q318
   have q321 := RankCircuits.Cash.Proof.preL q20 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q17 q81)
   have q322 := RankCircuits.Cash.Proof.preR q2 _ _ _ 1 (RankCircuits.Cash.Proof.preL q49 _ _ _ 3 q321)
   have q323 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q322 rfl
   have q324 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q2 _ q178 _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ q49 q178 q178 _ 3
     (@RankCircuits.Cash.Proof.preB ℝ _ q20 _ _ _ 1 1 q42))) rfl
   have q325 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q323 q324 (@RankCircuits.Cash.Proof.aj ℝ q17 q299 q309)
   have q326 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q49 _ _ _ 3 4 q321) rfl
   have q327 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q2 _ _ _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q49 q178 q81 q84 3 1 q321)) rfl
   have q328 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q326 q327 (@RankCircuits.Cash.Proof.aj ℝ q17 q112 q113)
   have q329 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q325 q328 q318
   have q331 := Grains.Proof.step _ _ _ q13 (@Grains.Proof.head _ q20 1000000 _ (@Grains.Proof.tail q49 _ 1000000 _ (@Grains.Proof.tail q2 q49 64 _ q11))) 0 0 _ 0 q81 q81 q82 rfl
   have q332 := Grains.Proof.step _ _ _ q12 (@Grains.Proof.head q49 _ 1000000 _ (@Grains.Proof.tail q2 q49 64 _ q11)) 0 0 _ 0 q81 q81 q331 rfl
   have q333 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q9 q10) (Grains.Proof.head _ _ _ _ q11) 1 4 _ 3 q81 q81 q332 rfl
   let q334 := RankCircuits.Cash.Proof.pre q49 1 q81
   let q335 := RankCircuits.Cash.Proof.pre q49 4 q81
   have q336 := Grains.Proof.step _ _ _ q9 q10 1 0 _ 191 q334 q335 q333 rfl
   let q337 := RankCircuits.Cash.Proof.pre q2 1 q334
   have q338 := Grains.Proof.step _ _ _ q8 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 6112 q337 q335 q336 rfl
   have q339 := Grains.Proof.step _ _ _ q7 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 195584 q337 q335 q338 rfl
   have q340 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q6 0 0 _ 195584 q337 q335 q339 rfl
   let q341 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q335
   have q342 := Grains.Proof.repay 1000000 195584 13 q337 q335 (RankCircuits.Cash.Proof.node q341 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q337))
     (Grains.Proof.b_one 1000000 rfl) q340 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q343 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q17 q335) rfl
   have q344 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q17 q337) rfl
   let q345 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q335
   let q346 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q337
   have q347 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q343 q344 (@RankCircuits.Cash.Proof.aj ℝ q17 q345 q346)
   have q348 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q342 q95 q347
   have q349 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q9 q10) (Grains.Proof.head _ _ _ _ q11) 0 4 _ 4 q81 q81 q332 rfl
   have q350 := Grains.Proof.step _ _ _ q9 q10 1 0 _ 255 q81 q335 q349 rfl
   have q351 := Grains.Proof.step _ _ _ q8 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 8160 q224 q335 q350 rfl
   have q352 := Grains.Proof.step _ _ _ q7 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 261120 q224 q335 q351 rfl
   have q353 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q6 0 0 _ 261120 q224 q335 q352 rfl
   have q354 := Grains.Proof.repay 1000000 261120 13 q224 q335 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q224) q341)
     (Grains.Proof.b_one 1000000 rfl) q353 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ q341)
   have q355 := @RankCircuits.Cash.Proof.hpos ℝ q17 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q356 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q17 q224) rfl
   have q357 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q17 q335) rfl
   let q358 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q224
   have q359 := @RankCircuits.Cash.Proof.aj ℝ q17 q358 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q335)
   have q360 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q356 q357 q359
   have q361 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q354 q355 q360
   have q362 := @RankCircuits.Cash.Proof.aLeaf ℝ q17 q335 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   let q363 := RankCircuits.Cash.Proof.leaf ⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q335
   have q364 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q362 (@RankCircuits.Cash.Proof.aj ℝ q17 q363 q346)
   have q365 := @RankCircuits.Cash.Proof.aj ℝ q17 q358 (RankCircuits.Cash.Proof.node q363 q346)
   have q366 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q364 q365
   have q367 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q348 q361 q366
   have q368 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q14 q77) (Grains.Proof.head _ _ _ _ q78) 0 1 _ 1 _ _ (Grains.Proof.nil q79) rfl
   have q369 := Grains.Proof.step _ _ _ q14 q77 0 0 _ 1000000 RankCircuits.Cash.Proof.eps q81 q368 rfl
   have q370 := Grains.Proof.step _ _ _ q13 (@Grains.Proof.head _ q20 1000000 _ (@Grains.Proof.tail q49 _ 1000000 _ (@Grains.Proof.tail q2 q49 64 _ q11))) 1 0 _ 999999999999 RankCircuits.Cash.Proof.eps q81 q369 rfl
   have q371 := Grains.Proof.step _ _ _ q12 (@Grains.Proof.head q49 _ 1000000 _ (@Grains.Proof.tail q2 q49 64 _ q11)) 0 0 _ 999999999999000000 q178 q81 q370 rfl
   have q372 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q9 q10) (Grains.Proof.head _ _ _ _ q11) 0 4 _ 999999999999000000000004 q178 q81 q371 rfl
   have q373 := Grains.Proof.step _ _ _ q9 q10 1 0 _ 63999999999936000000000255 q178 q335 q372 rfl
   have q374 := Grains.Proof.step _ _ _ q8 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2047999999997952000000008160 q190 q335 q373 rfl
   have q375 := Grains.Proof.step _ _ _ q7 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65535999999934464000000261120 q190 q335 q374 rfl
   have q376 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q6 0 0 _ 65535999999934464000000261120 q190 q335 q375 rfl
   have q377 := Grains.Proof.repay 1000000 65535999999934464000000261120 13 q190 q335 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
     ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q190) q341) (Grains.Proof.b_one 1000000 rfl) q376 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ q341)
   have q378 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q17 q190) rfl
   let q379 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q190
   have q380 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q378 q343 (@RankCircuits.Cash.Proof.aj ℝ q17 q379 q345)
   have q381 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q377 q95 q380
   have q382 := @RankCircuits.Cash.Proof.aLeaf ℝ q17 q335 (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   let q383 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q335
   have q384 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q382 (@RankCircuits.Cash.Proof.aj ℝ q17 q383 q346)
   let q385 := RankCircuits.Cash.Proof.node q358 q379
   have q386 := @RankCircuits.Cash.Proof.aj ℝ q17 q385 (RankCircuits.Cash.Proof.node q383 q346)
   have q387 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q17 q358 q379) q384 q386
   have q388 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q367 q381 q387
   have q389 := Grains.Proof.pos (⟨249999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _
     (Grains.Proof.pre_pos _ 4 _ q12 q103) rfl
   have q390 := @RankCircuits.Cash.Proof.aLeaf ℝ q17 q335 (⟨1, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨249999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q391 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q390 (@RankCircuits.Cash.Proof.aj ℝ q17 q341 q346)
   have q392 := @RankCircuits.Cash.Proof.aj ℝ q17 q385 (RankCircuits.Cash.Proof.node q341 q346)
   have q393 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q391 q392
   have q394 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q388 q389 q393
   have q396 := fun (q1 : ¬q5 ≤ precision P (Catalog.Fork.depth f)) => have q136 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q135 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
     have q157 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q136 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q103 rfl) q156 :); have q176 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q157
     (RankCircuits.Cash.Proof.heqMul _ _ _ q168 q164) q175 :); have q197 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q176 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q15 rfl) q196 :);
     have q239 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q197 q232 q238 :); have q253 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q239
     (Grains.Proof.pos (⟨1, 0, 0⟩) _ q240 rfl) q252 :); have q294 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q253 q293 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
     have q312 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q294 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q15 rfl) q311 :);
     have q320 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q119 q312 q319 :); have q330 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ q16 q320 q329 :);
     have q395 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q330 q394 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q385 _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ q227 q191 q358 q379 _ _ _
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q224 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q190 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q341 q346 _ _ _
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q335 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q337 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
     (RankCircuits.Cash.Proof.hfalse q395 :)
   exact Classical.byContradiction q396)

end Ready

namespace Wallet.Production

variable {y z : State W} {n : ℕ} {b : Bool} {s : P.Stamp}

set_option maxHeartbeats 4000000 in
/-- Certification persists via `Preserves` plus stability of projection price. -/
theorem certify (h : Production x.w (μ.portfolio f.input) b n y.w s)
    (good : P.GoodFork f)
    (fines : x.w.fines (μ.portfolio f.input) b n ≤ P.precision f.depth)
    (rich : y.w.Rich n (μ.portfolio f.input).slots)
    (p : y.w.Preserves n z.w d) (big : (P.s.T : ℝ) ≤ d)
    (delta : |x.value μ (printBlock f false) - z.value μ (printBlock f false)| ≤
      (P.s.F : ℝ)⁻¹) :
    Certified μ f b z d s := by
  have mint : Mint x.w y.w ⟨(f.child b).shape,s⟩ false n := by
    cases b <;> exact h.mint
  have plenty : y.w.Plenty n ⟨(f.child b).shape,s⟩ :=
    ⟨mint.hero,fun _ => Nat.cast_le.mpr mint.copies⟩
  have size : (f.src.size : ℝ) + 1 ≤ d := by (set_option backward.isDefEq.respectTransparency false in
                                              let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                              have q3 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (Scale.T P.s))
                                              let q4 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (Scale.T P.s)) 1 RankCircuits.Cash.Proof.eps
                                              have q5 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              let q6 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)
                                              let q7 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q4
                                              have q8 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 d) (RankCircuits.Cash.Proof.normNeg _ _ _ q3 q5) (@RankCircuits.Cash.Proof.aj ℝ q2 q6 q7)
                                              have q9 := @RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.ge _ _ _ q8 big
                                              have q10 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q11 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 d) q10
                                              have q12 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (SlotList.size (Catalog.Fork.src f)))
                                              have q13 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q12 (@RankCircuits.Cash.Proof.normOne ℝ q2) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                              let q14 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)
                                              have q15 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q14
                                              let q16 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size (Catalog.Fork.src f))) 1 RankCircuits.Cash.Proof.eps
                                              let q17 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q16
                                              have q18 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q14) q17
                                              have q19 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q13 q11 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q15 q18)
                                              have q21 := @RankCircuits.Cash.Proof.left0 ℝ _ q6 q7 q14 RankCircuits.Cash.Proof.z q7 q10 (@RankCircuits.Cash.Proof.azl ℝ q2 q7)
                                              have q22 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q7
                                              let q23 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q7
                                              have q24 := @RankCircuits.Cash.Proof.right1 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q14 (RankCircuits.Cash.Proof.node q6 q7) q7 q23 q21 q22
                                              have q25 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q24 (@RankCircuits.Cash.Proof.aj ℝ q2 q23 q17)
                                              have q27 := @RankCircuits.Cash.Proof.sendCmp ℝ q2 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (SlotList.size (Catalog.Fork.src f)) P.s.M (GoodFork.size good)
                                              have q28 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast P.s.M)
                                              have q29 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              let q30 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast P.s.M) 1 RankCircuits.Cash.Proof.eps
                                              have q31 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q30) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q16)
                                              have q32 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q28 (RankCircuits.Cash.Proof.normNeg _ _ _ q12 q29) q31
                                              have q34 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                              have q35 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q34
                                              have q36 := Grains.Proof.lower _ _ _ q35 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                              have q37 := Grains.Proof.lower _ _ _ q36 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                              have q38 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                              have q39 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                              have q40 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q37 q38) (Grains.Proof.head _ _ _ _ q39)
                                              have q41 := Grains.Proof.step _ _ _ q40 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q39)) 0 1 _ 1 _ _ (Grains.Proof.nil (Nat.cast (Scale.T P.s))) rfl
                                              have q42 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q37 q38) (Grains.Proof.head _ _ _ _ q39) 1 0 _ 999999 RankCircuits.Cash.Proof.eps q4 q41 rfl
                                              have q43 := Grains.Proof.step _ _ _ q37 q38 0 0 _ 63999936 q30 q4 q42 rfl
                                              have q44 := Grains.Proof.step _ _ _ q36 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                (Scale.grain P.s))))) 0 0 _ 2047997952 q30 q4 q43 rfl
                                              have q45 := Grains.Proof.step _ _ _ q35 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65535934464 q30 q4 q44 rfl
                                              have q46 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 65535934464 q30 q4 q45 rfl
                                              let q47 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q4
                                              have q48 := Grains.Proof.repay 1000000 65535934464 13 q30 q4 (RankCircuits.Cash.Proof.node q47 (RankCircuits.Cash.Proof.leaf
                                                ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q30)) (Grains.Proof.b_one 1000000 rfl) q46 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                              have q49 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                              have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q4) rfl
                                              have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q30) rfl
                                              let q52 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q4
                                              let q53 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q30
                                              have q54 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q50 q51 (@RankCircuits.Cash.Proof.aj ℝ q2 q52 q53)
                                              have q55 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q48 q49 q54
                                              have q56 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q37 q38) (Grains.Proof.head _ _ _ _ q39) 0 0 _ 1000000 RankCircuits.Cash.Proof.eps q4 q41 rfl
                                              have q57 := Grains.Proof.step _ _ _ q37 q38 0 0 _ 64000000 RankCircuits.Cash.Proof.eps q4 q56 rfl
                                              have q58 := Grains.Proof.step _ _ _ q36 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                (Scale.grain P.s))))) 0 0 _ 2048000000 RankCircuits.Cash.Proof.eps q4 q57 rfl
                                              have q59 := Grains.Proof.step _ _ _ q35 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                (Scale.grain P.s)))) 0 0 _ 65536000000 RankCircuits.Cash.Proof.eps q4 q58 rfl
                                              have q60 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q34 0 0 _ 65536000000 RankCircuits.Cash.Proof.eps q4 q59 rfl
                                              have q61 := Grains.Proof.repay 1000000 65536000000 13 RankCircuits.Cash.Proof.eps q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q47) (Grains.Proof.b_one 1000000 rfl) q60 rfl
                                                (@RankCircuits.Cash.Proof.aj ℝ _ _ q47)
                                              have q62 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q52
                                              have q63 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                                              have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) q63 rfl
                                              have q65 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q64 q50 q62
                                              have q66 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q61 q49 q65
                                              have q67 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q4 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                              let q68 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q4
                                              have q69 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q68
                                              have q70 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q68) q53
                                              have q71 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (RankCircuits.Cash.Proof.right1 _ _ _ _ _ q67 q69) q70
                                              have q72 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q55 q66 q71
                                              have q73 := Grains.Proof.lower _ _ _ q40 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q39))
                                              have q74 := Grains.Proof.pre_pos _ 1 _ q73 Grains.Proof.eps_pos
                                              have q75 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q74 rfl
                                              have q76 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q72 q75 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q53 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ q68 _ q47 _
                                                (@RankCircuits.Cash.Proof.aLeaf ℝ _ q4 _ _ _ rfl) (@RankCircuits.Cash.Proof.aj ℝ _ _ q47)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q53))
                                              have q78 := fun (q1 : ¬Nat.cast (SlotList.size (Catalog.Fork.src f)) + 1 ≤ d) => have q20 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q19
                                                (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q26 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q9 q20 q25 :);
                                                have q33 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q26 (RankCircuits.Cash.Proof.certify _ _ _ _ q32 q27) (@RankCircuits.Cash.Proof.left1 ℝ _ q23 q17 _ _ _
                                                (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ q17 _ _ q29 (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q23 _)) :);
                                                have q77 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q33 q76 (@RankCircuits.Cash.Proof.both ℝ _ q23 _ _ q53 _ _ _
                                                (@RankCircuits.Cash.Proof.both ℝ _ _ q7 _ q47 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q4 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _))
                                                (@RankCircuits.Cash.Proof.cLeaf ℝ _ q30 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q77 :)
                                              exact Classical.byContradiction q78)
  have e := fines.trans (prec_high good.2)
  have nn := (f.K.shape.prod f.I.shape).vol_nonneg
  refine ⟨p.plenty plenty,h.err.trans fines,?_,?_,?_,?_⟩
  · rw [h.rate]
    rw [value_false,value_false] at delta
    split <;> (first
               | (set_option backward.isDefEq.respectTransparency false in
                  let q2 := |Db.proj x.w.q (Mask.portfolio μ (Catalog.Fork.input f)) - Db.proj z.w.q (Mask.portfolio μ (Catalog.Fork.input f))|
                  let q3 : ℝ := Nat.cast (Scale.T P.s)
                  let q4 := q3 ^ 400
                  let q5 := 1 / q4
                  let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                  let q7 := RankCircuits.Cash.Proof.pre q4⁻¹ 1 RankCircuits.Cash.Proof.eps
                  have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q7) (@Eq.refl Bool true)
                  have q9 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) (@RankCircuits.Cash.Proof.normAtom ℝ q6 (q4⁻¹)) q8
                  have q10 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q6 1 q4) q9
                  have q11 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  let q12 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7
                  have q13 := @RankCircuits.Cash.Proof.normNeg ℝ _ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7) q12 q10 q11
                  let q14 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                  let q15 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q14
                  have q16 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q13 (@RankCircuits.Cash.Proof.ajs ℝ q6 q15 q12)
                  have q18 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                  have q19 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q18
                  have q20 := Grains.Proof.lower _ _ _ q19 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                  have q21 := Grains.Proof.lower _ _ _ q20 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                  have q22 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                  have q23 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                  have q24 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q21 q22) (Grains.Proof.head _ _ _ _ q23)
                  have q25 := Grains.Proof.lower _ _ _ q24 (@Grains.Proof.head _ q3 1000000 _ (@Grains.Proof.tail _ _ 64 _ q23))
                  have q26 := Grains.Proof.pre_pos _ 400 _ q25 Grains.Proof.eps_pos
                  have q27 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q7 RankCircuits.Cash.Proof.eps q7 400 (@RankCircuits.Cash.Proof.epsR ℝ q6 q7)
                  have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q27 (@Eq.refl Bool true)
                  have q29 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q14 RankCircuits.Cash.Proof.eps q14 400 (@RankCircuits.Cash.Proof.epsR ℝ q6 q14)
                  have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 (@Eq.refl Bool true)
                  let q31 := RankCircuits.Cash.Proof.pre q3 400 q7
                  have q32 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q31) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 400 q14))
                  have q33 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q28 q30 q32
                  have q35 := @RankCircuits.Cash.Proof.epsL ℝ q6 RankCircuits.Cash.Proof.eps
                  have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q35) rfl
                  have q37 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)) q36
                  have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 1 q35) rfl
                  have q39 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q37 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) q38
                  have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 3 3 q35) rfl
                  have q41 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q39 q40
                  have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 6 6 q35) rfl
                  have q43 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q41 q42
                  have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 12 12 q35) rfl
                  have q45 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q43 q44
                  have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 24 1 q35) rfl
                  have q47 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q45 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) q46
                  have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 25 25 q35) rfl
                  have q49 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q47 q48
                  have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 50 50 q35) rfl
                  have q51 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q49 q50
                  have q52 := RankCircuits.Cash.Proof.preB q3 _ _ _ 100 100 q35
                  have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q52 rfl
                  have q54 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q51 q53
                  have q55 := RankCircuits.Cash.Proof.preB q3 _ _ _ 200 200 q35
                  have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q55 rfl
                  have q57 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q54 q56
                  have q58 := RankCircuits.Cash.Proof.preL q3 _ _ _ 400 (@RankCircuits.Cash.Proof.epsL ℝ q6 q7)
                  have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q58 rfl
                  let q60 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q31
                  have q61 := @RankCircuits.Cash.Proof.ajs ℝ q6 q60 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                  have q62 := Grains.Proof.invert _ _ _ _ _ q57 (@RankCircuits.Cash.Proof.normAtom ℝ q6 (q4⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q26 rfl) q59 q61
                  have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q35 rfl
                  have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q31) (@Eq.refl Bool true)
                  have q65 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q60
                  have q66 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q60 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                    ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q60 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q60) q63 q64 q65
                  have q68 := Grains.Proof.lower _ _ _ q25 (@Grains.Proof.head q3 _ 1000000 _ (@Grains.Proof.tail _ q3 1000000 _ (@Grains.Proof.tail _ _ 64 _ q23)))
                  have q69 := Grains.Proof.pre_pos _ 1 _ q68 Grains.Proof.eps_pos
                  let q70 : ℝ := Nat.cast (Scale.F P.s)
                  let q71 := RankCircuits.Cash.Proof.pre q70 1 RankCircuits.Cash.Proof.eps
                  have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q71) rfl
                  have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q3 q14 q71 _ 400 (@RankCircuits.Cash.Proof.preR ℝ _ q70 q14 _ q14 1
                    (@RankCircuits.Cash.Proof.epsR ℝ q6 q14))) rfl
                  let q74 := RankCircuits.Cash.Proof.pre q70 1 q14
                  let q75 := RankCircuits.Cash.Proof.pre q3 400 q74
                  have q76 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q71) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q75)
                  have q77 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q72 q73 q76
                  have q79 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  let q80 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q14
                  have q81 := @RankCircuits.Cash.Proof.normNeg ℝ _ q2 q15 q80 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q79
                  let q82 := RankCircuits.Cash.Proof.pre q70⁻¹ 1 RankCircuits.Cash.Proof.eps
                  let q83 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q82
                  have q84 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 (q70⁻¹)) q81 (@RankCircuits.Cash.Proof.aj ℝ q6 q83 q80)
                  have q85 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q84 delta
                  have q86 := RankCircuits.Cash.Proof.preR q70 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q14)
                  have q87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q86 rfl
                  have q88 := RankCircuits.Cash.Proof.preR q70 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q82)
                  have q89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q88 rfl
                  let q90 := RankCircuits.Cash.Proof.pre q70 1 q82
                  let q91 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q90
                  have q92 := @RankCircuits.Cash.Proof.ajs ℝ q6 q91 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q74)
                  have q93 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q89 q87 q92
                  have q94 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q85 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q69 rfl) q93
                  have q95 := RankCircuits.Cash.Proof.preL q70 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q82)
                  have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q95 rfl
                  have q97 := @RankCircuits.Cash.Proof.ajs ℝ q6 q91 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                  let q98 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q71
                  have q99 := Grains.Proof.invert q70 q98 q83 q91 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q91) (@RankCircuits.Cash.Proof.normAtom ℝ q6 q70)
                    (@RankCircuits.Cash.Proof.normAtom ℝ q6 (q70⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q69 rfl) q96 q97
                  have q100 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q35 rfl
                  have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q90) (@Eq.refl Bool true)
                  have q102 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q90)
                  have q103 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q100 q101 q102
                  have q104 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q94 (RankCircuits.Cash.Proof.heqMul _ _ _ q99 q103) (@RankCircuits.Cash.Proof.both ℝ _ _ q91 _ _ _ _ _
                    (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q90 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
                  let q105 := RankCircuits.Cash.Proof.pre q3 400 RankCircuits.Cash.Proof.eps
                  have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q105) rfl
                  have q107 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q74 RankCircuits.Cash.Proof.eps q74 400 (@RankCircuits.Cash.Proof.epsR ℝ q6 q74)
                  have q108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q107 (@Eq.refl Bool true)
                  have q109 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q105) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q75)
                  have q110 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q106 q108 q109
                  have q111 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q104 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q26 rfl) q110
                  have q113 := Grains.Proof.step _ _ _ q25 (@Grains.Proof.head q3 q70 1000000 _ (@Grains.Proof.tail _ q3 1000000 _ (@Grains.Proof.tail _ _ 64 _ q23))) 0 1 _ 1 _ _ (Grains.Proof.nil q70) rfl
                  have q114 := Grains.Proof.step _ _ _ q24 (@Grains.Proof.head _ q3 1000000 _ (@Grains.Proof.tail _ _ 64 _ q23)) 400 0 _ 999600 RankCircuits.Cash.Proof.eps q71 q113 rfl
                  have q115 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q21 q22) (Grains.Proof.head _ _ _ _ q23) 0 0 _ 999600000000 q105 q71 q114 rfl
                  have q116 := Grains.Proof.step _ _ _ q21 q22 0 0 _ 63974400000000 q105 q71 q115 rfl
                  have q117 := Grains.Proof.step _ _ _ q20 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2047180800000000 q105 q71 q116 rfl
                  have q118 := Grains.Proof.step _ _ _ q19 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65509785600000000 q105 q71 q117 rfl
                  have q119 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q18 0 0 _ 65509785600000000 q105 q71 q118 rfl
                  have q120 := Grains.Proof.repay 1000000 65509785600000000 13 q105 q71 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                    ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q105) q98) (Grains.Proof.b_one 1000000 rfl) q119 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ q98)
                  have q121 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                  have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                    (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q105) rfl
                  have q123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                    (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q71) rfl
                  let q124 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q105
                  have q125 := @RankCircuits.Cash.Proof.aj ℝ q6 q124 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q71)
                  have q126 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q122 q123 q125
                  have q127 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q120 q121 q126
                  have q128 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q69 rfl
                  have q129 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q71 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                    (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                  have q130 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q129 (@RankCircuits.Cash.Proof.aj ℝ q6 q124 q98)
                  have q131 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q127 q128 q130
                  have q133 := fun (q1 : ¬q2 ≤ q5) => have q17 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q16 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                    have q34 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q17 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q26 rfl) q33 :); have q67 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q34
                    (RankCircuits.Cash.Proof.heqMul _ _ _ q62 q66) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ q60 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q31 _ _ (@Eq.refl Bool true))
                    (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q78 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q67 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q69 rfl) q77 :);
                    have q112 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q78 q111 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
                    (@RankCircuits.Cash.Proof.cLeaf ℝ _ q75 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                    have q132 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q112 q131 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q124 q98 _ _ _
                    (@RankCircuits.Cash.Proof.cLeaf ℝ _ q105 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q71 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q132 :)
                  exact Classical.byContradiction q133)
               | (set_option backward.isDefEq.respectTransparency false in
                  let q2 := Mask.portfolio μ (Catalog.Fork.input f)
                  let q3 := wr q2
                  let q4 := Db.proj x.w.q q2
                  let q5 := Db.proj z.w.q q2
                  let q6 := q3 - q4 - (q3 - q5)
                  let q7 := |q6|
                  let q8 : ℝ := Nat.cast (Scale.T P.s)
                  let q9 := q8 ^ 400
                  let q11 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                  let q12 := |q6|
                  let q13 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
                  have q14 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q15 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q5) q14
                  let q16 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps)
                  let q17 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q13
                  have q18 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q3) q15 (@RankCircuits.Cash.Proof.ajs ℝ q11 q16 q17)
                  have q19 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q20 := @RankCircuits.Cash.Proof.azl ℝ q11 RankCircuits.Cash.Proof.z
                  have q21 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 (RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q22 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q19 q21 q20
                  let q23 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
                  have q24 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q25 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q4) q24
                  let q26 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q23
                  have q27 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q3) q25 (@RankCircuits.Cash.Proof.ajs ℝ q11 q16 q26)
                  let q28 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q13
                  have q29 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q21 (@RankCircuits.Cash.Proof.azr ℝ q11 q28)
                  have q30 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q29 (@RankCircuits.Cash.Proof.aj ℝ q11 q26 q28)
                  have q31 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q27 (RankCircuits.Cash.Proof.normNeg _ _ _ q18 q22) q30
                  let q32 := RankCircuits.Cash.Proof.pre q7 1 RankCircuits.Cash.Proof.eps
                  have q33 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q34 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q7) q33
                  let q35 := RankCircuits.Cash.Proof.node q26 q28
                  let q36 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q32
                  have q37 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q31 q34 (@RankCircuits.Cash.Proof.aj ℝ q11 q35 q36)
                  have q39 := fun (q10 : q12 = q6) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q37 q10
                  have q41 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q42 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q41 q14 q20
                  let q43 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q23
                  let q44 := RankCircuits.Cash.Proof.node q43 q17
                  have q45 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q31 q42) q34 (@RankCircuits.Cash.Proof.aj ℝ q11 q44 q36)
                  have q47 := fun (q40 : q12 = -q6) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q45 q40
                  have q48 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q11 q6)
                  let q50 := RankCircuits.Cash.Proof.pre q9⁻¹ 1 RankCircuits.Cash.Proof.eps
                  have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q11 q50) (@Eq.refl Bool true)
                  have q52 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q11) (@RankCircuits.Cash.Proof.normAtom ℝ q11 (q9⁻¹)) q51
                  have q53 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q11 1 q9) q52
                  have q54 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q55 := @RankCircuits.Cash.Proof.normNeg ℝ _ (1 / q9) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q50) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q50) q53 q54
                  have q56 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q7) q55 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                  have q58 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                  have q59 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q58
                  have q60 := Grains.Proof.lower _ _ _ q59 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                  have q61 := Grains.Proof.lower _ _ _ q60 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                  have q62 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                  have q63 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                  have q64 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q61 q62) (Grains.Proof.head _ _ _ _ q63)
                  have q65 := Grains.Proof.lower _ _ _ q64 (@Grains.Proof.head _ q8 1000000 _ (@Grains.Proof.tail _ _ 64 _ q63))
                  have q66 := Grains.Proof.pre_pos _ 400 _ q65 Grains.Proof.eps_pos
                  have q67 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q50 RankCircuits.Cash.Proof.eps q50 400 (@RankCircuits.Cash.Proof.epsR ℝ q11 q50)
                  have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q67 (@Eq.refl Bool true)
                  have q69 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q32 RankCircuits.Cash.Proof.eps q32 400 (@RankCircuits.Cash.Proof.epsR ℝ q11 q32)
                  have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q69 (@Eq.refl Bool true)
                  let q71 := RankCircuits.Cash.Proof.pre q8 400 q50
                  have q72 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q71) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q8 400 q32))
                  have q73 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q68 q70 q72
                  have q75 := @RankCircuits.Cash.Proof.epsL ℝ q11 RankCircuits.Cash.Proof.eps
                  have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 1 1 q75) rfl
                  have q77 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q8 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q8)) q76
                  have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 2 1 q75) rfl
                  have q79 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q77 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q8) q78
                  have q80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 3 3 q75) rfl
                  have q81 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q79 q80
                  have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 6 6 q75) rfl
                  have q83 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q81 q82
                  have q84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 12 12 q75) rfl
                  have q85 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q83 q84
                  have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 24 1 q75) rfl
                  have q87 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q85 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q8) q86
                  have q88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 25 25 q75) rfl
                  have q89 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q87 q88
                  have q90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 50 50 q75) rfl
                  have q91 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q89 q90
                  have q92 := RankCircuits.Cash.Proof.preB q8 _ _ _ 100 100 q75
                  have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q92 rfl
                  have q94 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q91 q93
                  have q95 := RankCircuits.Cash.Proof.preB q8 _ _ _ 200 200 q75
                  have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q95 rfl
                  have q97 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q94 q96
                  have q98 := RankCircuits.Cash.Proof.preL q8 _ _ _ 400 (@RankCircuits.Cash.Proof.epsL ℝ q11 q50)
                  have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q98 rfl
                  let q100 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q71
                  have q101 := @RankCircuits.Cash.Proof.ajs ℝ q11 q100 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                  have q102 := Grains.Proof.invert _ _ _ _ _ q97 (@RankCircuits.Cash.Proof.normAtom ℝ q11 (q9⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q66 rfl) q99 q101
                  have q103 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q75 rfl
                  have q104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q71) (@Eq.refl Bool true)
                  have q105 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q100
                  have q106 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q100 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                    ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q100 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q100) q103 q104 q105
                  have q108 := Grains.Proof.lower _ _ _ q65 (@Grains.Proof.head q8 _ 1000000 _ (@Grains.Proof.tail _ q8 1000000 _ (@Grains.Proof.tail _ _ 64 _ q63)))
                  have q109 := Grains.Proof.pre_pos _ 1 _ q108 Grains.Proof.eps_pos
                  let q110 : ℝ := Nat.cast (Scale.F P.s)
                  let q111 := RankCircuits.Cash.Proof.pre q110 1 RankCircuits.Cash.Proof.eps
                  have q112 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q11 q111) rfl
                  have q113 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q8 q32 q111 _ 400 (@RankCircuits.Cash.Proof.preR ℝ _ q110 q32 _ q32 1
                    (@RankCircuits.Cash.Proof.epsR ℝ q11 q32))) rfl
                  let q114 := RankCircuits.Cash.Proof.pre q110 1 q32
                  let q115 := RankCircuits.Cash.Proof.pre q8 400 q114
                  have q116 := @RankCircuits.Cash.Proof.ajs ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q111) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q115)
                  have q117 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q112 q113 q116
                  have q119 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normNeg ℝ _ _ q44 q35 (@RankCircuits.Cash.Proof.normSub ℝ _ q4 q5 q43 q17 q44 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q4) q15
                    (@RankCircuits.Cash.Proof.aj ℝ _ q43 q17)) (@RankCircuits.Cash.Proof.both ℝ _ q43 q17 q26 q28 _ _ _ q24 q19 q20)) q42
                  let q120 := q4 - q5
                  let q121 := |q120|
                  let q122 := RankCircuits.Cash.Proof.pre q121 1 RankCircuits.Cash.Proof.eps
                  let q123 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q122
                  have q124 := @RankCircuits.Cash.Proof.aj ℝ q11 q43 (RankCircuits.Cash.Proof.node q17 q123)
                  have q125 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q11 q123 q17) q124
                  have q126 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q121) q119 q125
                  have q127 := @And.right (0 ≤ |q120|) (q120 ≤ |q120| ∧ -q120 ≤ |q120| ∧ (|q120| = q120 ∨ |q120| = -q120)) (@RankCircuits.Cash.Rules.abs_rule ℝ q11 q120)
                  have q128 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q126 (And.left (And.right q127))
                  have q129 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q23) rfl
                  have q130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q13) rfl
                  have q131 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q129 q130 (@RankCircuits.Cash.Proof.aj ℝ q11 q43 q17)
                  have q132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q32) rfl
                  have q133 := @RankCircuits.Cash.Proof.aj ℝ q11 q44 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q32)
                  have q134 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q131 q132 q133
                  have q135 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q23) rfl
                  have q136 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q13) rfl
                  have q137 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q135 q136 (@RankCircuits.Cash.Proof.aj ℝ q11 q26 q28)
                  have q138 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q32) rfl
                  have q139 := @RankCircuits.Cash.Proof.mulL ℝ _ q44 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q32) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q35 q36 (RankCircuits.Cash.Proof.node q35 q36) q137 q138
                    (@RankCircuits.Cash.Proof.aj ℝ q11 q35 q36)
                  have q141 := @RankCircuits.Cash.Proof.left0 ℝ _ q17 q123 q28 RankCircuits.Cash.Proof.z q123 q19 (@RankCircuits.Cash.Proof.azl ℝ q11 q123)
                  have q142 := @RankCircuits.Cash.Proof.both ℝ _ q43 (RankCircuits.Cash.Proof.node q17 q123) q26 q28 RankCircuits.Cash.Proof.z q123 q123 q24 q141 (@RankCircuits.Cash.Proof.azl ℝ q11 q123)
                  have q143 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q142 (@RankCircuits.Cash.Proof.aj ℝ q11 q123 q36)
                  have q145 := RankCircuits.Cash.Proof.preR q110 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q11 q32)
                  have q146 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q145 rfl
                  have q147 := @RankCircuits.Cash.Proof.preR ℝ _ q110 q122 RankCircuits.Cash.Proof.eps q122 1 (@RankCircuits.Cash.Proof.epsR ℝ q11 q122)
                  have q148 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q147 (@Eq.refl Bool true)
                  let q149 := RankCircuits.Cash.Proof.pre q110 1 q122
                  have q150 := @RankCircuits.Cash.Proof.ajs ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q149) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q114)
                  have q151 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q148 q146 q150
                  have q153 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q122 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q154 := @RankCircuits.Cash.Proof.normNeg ℝ _ q121 q123 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q122) (@RankCircuits.Cash.Proof.normAtom ℝ q11 q121) q153
                  let q155 := RankCircuits.Cash.Proof.pre q110⁻¹ 1 RankCircuits.Cash.Proof.eps
                  have q156 := @RankCircuits.Cash.Proof.ajs ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q155) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q122)
                  have q157 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 (q110⁻¹)) q154 q156
                  have q158 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q157 delta
                  have q159 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q147 rfl
                  have q160 := RankCircuits.Cash.Proof.preR q110 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q11 q155)
                  have q161 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q160 rfl
                  let q162 := RankCircuits.Cash.Proof.pre q110 1 q155
                  let q163 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q162
                  have q164 := @RankCircuits.Cash.Proof.ajs ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q149) q163
                  have q165 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q159 q161 q164
                  have q166 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q158 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q109 rfl) q165
                  have q167 := RankCircuits.Cash.Proof.preL q110 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q11 q155)
                  have q168 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q167 rfl
                  have q169 := @RankCircuits.Cash.Proof.ajs ℝ q11 q163 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                  let q170 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q111
                  have q171 := Grains.Proof.invert q110 q170 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q155) q163 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q163)
                    (@RankCircuits.Cash.Proof.normAtom ℝ q11 q110) (@RankCircuits.Cash.Proof.normAtom ℝ q11 (q110⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q109 rfl) q168 q169
                  have q172 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q75 rfl
                  have q173 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q162) (@Eq.refl Bool true)
                  have q174 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q162)
                  have q175 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q172 q173 q174
                  have q176 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q166 (RankCircuits.Cash.Proof.heqMul _ _ _ q171 q175) (@RankCircuits.Cash.Proof.left0 ℝ _ q163 _ _ _ _
                    (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q163 _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q162 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                  let q178 := RankCircuits.Cash.Proof.pre q8 400 RankCircuits.Cash.Proof.eps
                  have q179 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q11 q178) rfl
                  have q180 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q114 RankCircuits.Cash.Proof.eps q114 400 (@RankCircuits.Cash.Proof.epsR ℝ q11 q114)
                  have q181 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q180 (@Eq.refl Bool true)
                  have q182 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q178) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q115)
                  have q183 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q179 q181 q182
                  have q186 := Grains.Proof.step _ _ _ q65 (@Grains.Proof.head q8 q110 1000000 _ (@Grains.Proof.tail _ q8 1000000 _ (@Grains.Proof.tail _ _ 64 _ q63))) 0 1 _ 1 _ _ (Grains.Proof.nil q110) rfl
                  have q187 := Grains.Proof.step _ _ _ q64 (@Grains.Proof.head _ q8 1000000 _ (@Grains.Proof.tail _ _ 64 _ q63)) 400 0 _ 999600 RankCircuits.Cash.Proof.eps q111 q186 rfl
                  have q188 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q61 q62) (Grains.Proof.head _ _ _ _ q63) 0 0 _ 999600000000 q178 q111 q187 rfl
                  have q189 := Grains.Proof.step _ _ _ q61 q62 0 0 _ 63974400000000 q178 q111 q188 rfl
                  have q190 := Grains.Proof.step _ _ _ q60 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2047180800000000 q178 q111 q189 rfl
                  have q191 := Grains.Proof.step _ _ _ q59 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65509785600000000 q178 q111 q190 rfl
                  have q192 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q58 0 0 _ 65509785600000000 q178 q111 q191 rfl
                  have q193 := Grains.Proof.repay 1000000 65509785600000000 13 q178 q111 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                    ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q178) q170) (Grains.Proof.b_one 1000000 rfl) q192 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ q170)
                  have q194 := @RankCircuits.Cash.Proof.hpos ℝ q11 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                  have q195 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                    (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q178) rfl
                  have q196 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                    (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q111) rfl
                  let q197 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q178
                  have q198 := @RankCircuits.Cash.Proof.aj ℝ q11 q197 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q111)
                  have q199 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q195 q196 q198
                  have q200 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q193 q194 q199
                  have q201 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q109 rfl
                  have q202 := @RankCircuits.Cash.Proof.aLeaf ℝ q11 q111 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                    (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                  have q203 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q202 (@RankCircuits.Cash.Proof.aj ℝ q11 q197 q170)
                  have q204 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q200 q201 q203
                  have q208 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q121 q120 q123 q35 _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q121)
                    (@RankCircuits.Cash.Proof.normNeg ℝ _ q120 q44 q35 (@RankCircuits.Cash.Proof.normSub ℝ _ q4 q5 q43 q17 q44 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q4) q15 (@RankCircuits.Cash.Proof.aj ℝ q11 q43 q17))
                    (@RankCircuits.Cash.Proof.both ℝ _ q43 q17 q26 q28 _ _ _ q24 q19 q20)) (@RankCircuits.Cash.Proof.right1 ℝ _ q26 q28 q123 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q123 q28) (@RankCircuits.Cash.Proof.aj ℝ _ q26 _)))
                    (And.left q127)
                  have q217 := fun (q1 : ¬q7 ≤ 1 / q9) => have q57 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q56 (@RankCircuits.Cash.Proof.negLE ℝ _ q7 _ q1) :);
                    have q74 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q57 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q66 rfl) q73 :); have q107 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q74
                    (RankCircuits.Cash.Proof.heqMul _ _ _ q102 q106) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ q100 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q71 _ _ (@Eq.refl Bool true))
                    (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q118 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q107 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q109 rfl) q117 :);
                    have q206 := (fun (q49 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q35 q36)) => have q140 := (RankCircuits.Cash.Proof.heqMul _ _ _
                    (RankCircuits.Cash.Proof.heqMul _ _ _ q49 q134) q139 :); have q144 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q128 q140 q143 :); have q152 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q144
                    (Grains.Proof.pos (⟨1, 0, 0⟩) _ q109 rfl) q151 :); have q177 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q152 q176
                    (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q149 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) :);
                    have q184 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q177 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q66 rfl) q183 :);
                    have q185 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q118 q184 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
                    (@RankCircuits.Cash.Proof.cLeaf ℝ _ q115 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                    have q205 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q185 q204 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q197 q170 _ _ _
                    (@RankCircuits.Cash.Proof.cLeaf ℝ _ q178 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q111 _ _ (@Eq.refl Bool true)) q20) :); (RankCircuits.Cash.Proof.hfalse q205 :) :); have q215 := (fun
                    (q207 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q44 q36)) => have q209 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q208 q207
                    (@RankCircuits.Cash.Proof.right0 ℝ _ q44 q36 _ q123 _ (@RankCircuits.Cash.Proof.both ℝ _ q26 _ q43 q17 _ q123 q123 q41 (@RankCircuits.Cash.Proof.left0 ℝ _ q28 q123 q17 _ q123 q14
                    (@RankCircuits.Cash.Proof.azl ℝ q11 q123)) (@RankCircuits.Cash.Proof.azl ℝ q11 q123)) (@RankCircuits.Cash.Proof.aj ℝ q11 q123 q36)) :);
                    have q210 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q209 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q109 rfl) q151 :);
                    have q211 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q210 q176 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                    (@RankCircuits.Cash.Proof.cLeaf ℝ _ q149 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q212 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q211 (Grains.Proof.pos
                    (⟨1, 0, 0⟩) _ q66 rfl) q183 :); have q213 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q118 q212 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                    (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q115 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                    have q214 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q213 q204 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q197 q170 _ _ _
                    (@RankCircuits.Cash.Proof.cLeaf ℝ _ q178 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q111 _ _ (@Eq.refl Bool true)) q20) :); (RankCircuits.Cash.Proof.hfalse q214 :) :);
                    (Or.elim (Or.imp q39 q47 (And.right (And.right q48))) q206 q215 :)
                  exact Classical.byContradiction q217))
  · rintro rfl
    refine le_trans (p.cold (A := Bundle.minusK (μ.portfolio f.input) (s.one _)) ?_ ?_) ?_
    · rw [Bundle.slots_minusK]; exact rich.prod plenty.rich
    · simpa only [_root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_eq, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.card_bag, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.port_seed, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.l_wrap, _root_.OAI.NumberTheory.EllipticRank.Inv.Coupon.slots_saw, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.slots_blueprint, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Stamp.l_one, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_mk, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_pi, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_read, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.slots_printBlock, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Fork.l_input, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusI, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Rename.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.l_portfolio, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_turn, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusK, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_diff, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Tape.slots_block, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_copies, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_noop, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_key, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_tap, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_fuse, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_c, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_ofBag, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_aux, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_proj, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_pi,Nat.cast_add,Nat.cast_one] using size
    · refine (h.kernel rfl).trans ?_
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := wr (Mask.portfolio μ (Catalog.Fork.input f))
       let q3 := Wallet.fines x.w (Mask.portfolio μ (Catalog.Fork.input f)) false n
       let q4 : ℝ := Nat.cast P.s.G
       let q5 := Shape.vol (Shape.prod (Shape.Code.shape f.K) (Shape.Code.shape f.I))
       let q6 := q2 + q3 + q4 * Scale.fee P.s q5
       let q7 := q4 ^ 60
       let q8 : ℝ := Nat.cast (Scale.T P.s)
       let q9 := q8 ^ 400
       have q10 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
       have q11 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q10
       have q12 := Grains.Proof.lower _ _ _ q11 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
       have q13 := Grains.Proof.lower _ _ _ q12 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
       have q14 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
       have q15 := Grains.Proof.pre_pos _ 63 _ (Grains.Proof.lower _ _ _ q13 q14) Grains.Proof.eps_pos
       let q16 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       have q17 := @RankCircuits.Cash.Proof.certify _ q16 RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q5) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
         (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) nn
       have q18 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
       have q19 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q13 q14) (Grains.Proof.head _ _ _ _ q18)
       have q20 := Grains.Proof.lower _ _ _ q19 (@Grains.Proof.head _ q8 1000000 _ (@Grains.Proof.tail q4 _ 64 _ q18))
       have q21 := Grains.Proof.lower _ _ _ q20 (@Grains.Proof.head q8 _ 1000000 _ (@Grains.Proof.tail _ q8 1000000 _ (@Grains.Proof.tail q4 _ 64 _ q18)))
       have q22 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail q8 _ 1000000 _ (@Grains.Proof.tail _ q8 1000000 _ (@Grains.Proof.tail q4 _ 64 _ q18)))
       have q23 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail q8 _ 1000000 _ (@Grains.Proof.tail _ q8 1000000 _ (@Grains.Proof.tail q4 _ 64 _ q18)))
       let q24 := Scale.H P.s
       have q25 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q21 q22) (Grains.Proof.head _ _ _ _ q23) 1 1 _ 0 _ _ (Grains.Proof.nil q24) rfl
       let q26 := RankCircuits.Cash.Proof.pre q24 1 RankCircuits.Cash.Proof.eps
       have q27 := Grains.Proof.step _ _ _ q21 q22 0 0 _ 0 q26 q26 q25 rfl
       have q28 := Grains.Proof.step _ _ _ q20 (@Grains.Proof.head q8 _ 1000000 _ (@Grains.Proof.tail _ q8 1000000 _ (@Grains.Proof.tail q4 _ 64 _ q18))) 0 0 _ 0 q26 q26 q27 rfl
       have q29 := Grains.Proof.step _ _ _ q19 (@Grains.Proof.head _ q8 1000000 _ (@Grains.Proof.tail q4 _ 64 _ q18)) 500 500 _ 0 q26 q26 q28 rfl
       let q30 := RankCircuits.Cash.Proof.pre q8 500 q26
       have q31 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q13 q14) (Grains.Proof.head _ _ _ _ q18) 0 0 _ 0 q30 q30 q29 rfl
       have q32 := Grains.Proof.step _ _ _ q13 q14 0 3 _ 3 q30 q30 q31 rfl
       let q33 := RankCircuits.Cash.Proof.pre q4 3 q30
       have q34 := Grains.Proof.step _ _ _ q12 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 96 q30 q33 q32 rfl
       have q35 := Grains.Proof.step _ _ _ q11 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 3072 q30 q33 q34 rfl
       have q36 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q10 0 0 _ 3072 q30 q33 q35 rfl
       let q37 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q33
       have q38 := Grains.Proof.repay 1000000 3072 13 q30 q33 (RankCircuits.Cash.Proof.node q37 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q30))
         (Grains.Proof.b_one 1000000 rfl) q36 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       have q39 := @RankCircuits.Cash.Proof.hpos ℝ q16 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
       have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q16 q33) rfl
       have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q16 q30) rfl
       let q42 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q30
       have q43 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q33) q42
       have q44 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q40 q41 q43
       have q45 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q38 q39 q44
       have q46 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q21 q22) (Grains.Proof.head _ _ _ _ q23)
       have q47 := Grains.Proof.pre_pos _ 1 _ q46 Grains.Proof.eps_pos
       have q48 := Grains.Proof.pre_pos _ 3 _ (Grains.Proof.lower _ _ _ q13 q14) (Grains.Proof.pre_pos _ 500 _ q20 q47)
       have q49 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q48 rfl
       have q50 := @RankCircuits.Cash.Proof.aLeaf ℝ q16 q33 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
       have q51 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q50 (@RankCircuits.Cash.Proof.aj ℝ q16 q37 q42)
       have q52 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q45 q49 q51
       let q53 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
       have q54 := RankCircuits.Cash.Proof.preR q24 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q16 q53)
       have q55 := RankCircuits.Cash.Proof.preR q4 _ _ _ 3 (RankCircuits.Cash.Proof.preR q8 _ _ _ 500 q54)
       have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q55 rfl
       have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q8 _ _ _ 500 q54) rfl
       let q58 := RankCircuits.Cash.Proof.pre q24 1 q53
       let q59 := RankCircuits.Cash.Proof.pre q8 500 q58
       let q60 := RankCircuits.Cash.Proof.pre q4 3 q59
       have q61 := @RankCircuits.Cash.Proof.ajs ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q60) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q59)
       have q62 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q56 q57 q61
       have q63 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q17 q52 q62
       have q64 := Grains.Proof.pre_pos _ 400 _ q20 Grains.Proof.eps_pos
       have q65 := Grains.Proof.pre_pos _ 61 _ (Grains.Proof.lower _ _ _ q13 q14) Grains.Proof.eps_pos
       let q66 := q4 ^ 64
       let q67 := RankCircuits.Cash.Proof.pre q66⁻¹ 1 RankCircuits.Cash.Proof.eps
       have q68 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q16 q67)
       have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q68 (@Eq.refl Bool true)
       have q70 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q16 q5) (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q66⁻¹)) q69
       have q71 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q16 q5 q66) q70
       have q72 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q24⁻¹)) q71 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       let q73 := RankCircuits.Cash.Proof.pre q24⁻¹ 1 RankCircuits.Cash.Proof.eps
       have q74 := RankCircuits.Cash.Proof.preL q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q16 q73)
       have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q74 rfl
       let q76 := RankCircuits.Cash.Proof.pre q5 1 q67
       have q77 := RankCircuits.Cash.Proof.preL q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q16 q76)
       have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q77 (@Eq.refl Bool true)
       let q79 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 1 q73)
       let q80 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 1 q76)
       have q81 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q75 q78 (@RankCircuits.Cash.Proof.ajs ℝ q16 q79 q80)
       have q82 := RankCircuits.Cash.Proof.normMul _ (Scale.dust P.s + q5 / q66) _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q16 q4) q72 q81
       let q83 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)
       let q84 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
       let q85 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q84
       have q86 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q16 q2) (@RankCircuits.Cash.Proof.normAtom ℝ q16 q3) (@RankCircuits.Cash.Proof.aj ℝ q16 q83 q85)
       let q87 := RankCircuits.Cash.Proof.node q85 q80
       have q88 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q16 q85 q80) (@RankCircuits.Cash.Proof.aj ℝ q16 q83 q87)
       have q89 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.node q83 q87) q79
       have q90 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q86 q82 (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q88 q89)
       let q91 := RankCircuits.Cash.Proof.pre q7⁻¹ 1 RankCircuits.Cash.Proof.eps
       have q92 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q16 q91)
       have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q92 (@Eq.refl Bool true)
       have q94 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q16 q5) (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q7⁻¹)) q93
       have q95 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q16 q5 q7) q94
       have q96 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q16 q2) q95 (@RankCircuits.Cash.Proof.aj ℝ _ q83 _)
       let q97 := RankCircuits.Cash.Proof.pre q9⁻¹ 1 RankCircuits.Cash.Proof.eps
       have q98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q16 q97) (@Eq.refl Bool true)
       have q99 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q16) (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q9⁻¹)) q98
       have q100 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q16 1 q9) q99
       have q101 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q96 q100 (@RankCircuits.Cash.Proof.left1 ℝ _ q83 _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ q83 _))
       have q102 := @RankCircuits.Cash.Proof.azl ℝ q16 RankCircuits.Cash.Proof.z
       have q103 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q104 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q97 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q105 := RankCircuits.Cash.Proof.pre q5 1 q91
       have q106 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q105 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q107 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q104 q106 q102
       have q108 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q103 q107 q102
       have q109 := RankCircuits.Cash.Proof.normSub q6 _ _ _ _ q90 (RankCircuits.Cash.Proof.normNeg _ _ _ q101 q108) (@RankCircuits.Cash.Proof.both ℝ _ _ q79 _ _ q87 _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ q83 q87 _ _ q87 q103
         (@RankCircuits.Cash.Proof.azl ℝ _ q87)) (@RankCircuits.Cash.Proof.aj ℝ _ q79 _) (@RankCircuits.Cash.Proof.aj ℝ _ q87 _))
       have q111 := Grains.Proof.pre_pos _ 64 _ (Grains.Proof.lower _ _ _ q13 q14) Grains.Proof.eps_pos
       have q112 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q84 RankCircuits.Cash.Proof.eps q84 64 (@RankCircuits.Cash.Proof.epsR ℝ q16 q84)
       have q113 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q112 (@Eq.refl Bool true)
       have q114 := @RankCircuits.Cash.Proof.preB ℝ _ q4 q76 RankCircuits.Cash.Proof.eps q76 1 64 (@RankCircuits.Cash.Proof.epsR ℝ q16 q76)
       have q115 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q114 (@Eq.refl Bool true)
       let q116 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 64 q84)
       let q117 := RankCircuits.Cash.Proof.pre q4 65 q76
       let q118 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q117
       have q119 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q113 q115 (@RankCircuits.Cash.Proof.aj ℝ q16 q116 q118)
       have q120 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q97 RankCircuits.Cash.Proof.eps q97 64 (@RankCircuits.Cash.Proof.epsR ℝ q16 q97)
       have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q120 (@Eq.refl Bool true)
       have q122 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q105 RankCircuits.Cash.Proof.eps q105 64 (@RankCircuits.Cash.Proof.epsR ℝ q16 q105)
       have q123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q122 (@Eq.refl Bool true)
       let q124 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 64 q97)
       let q125 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 64 q105)
       have q126 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q121 q123 (@RankCircuits.Cash.Proof.aj ℝ q16 q124 q125)
       have q127 := RankCircuits.Cash.Proof.preB q4 _ _ _ 1 64 (@RankCircuits.Cash.Proof.epsR ℝ q16 q73)
       have q128 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q127 rfl
       let q129 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 65 q73)
       let q130 := RankCircuits.Cash.Proof.node q124 q125
       have q131 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q128 q126 (@RankCircuits.Cash.Proof.aj ℝ q16 q129 q130)
       have q132 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q119 q131 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q134 := @RankCircuits.Cash.Proof.epsL ℝ q16 RankCircuits.Cash.Proof.eps
       have q135 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 1 1 q134) rfl
       have q136 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q4 _ (@RankCircuits.Cash.Proof.normAtom ℝ q16 q4)) q135
       have q137 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 2 2 q134) rfl
       have q138 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q136 q137
       have q139 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 4 4 q134) rfl
       have q140 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q138 q139
       have q141 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 8 8 q134) rfl
       have q142 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q140 q141
       have q143 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 16 16 q134) rfl
       have q144 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q142 q143
       have q145 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 32 32 q134) rfl
       have q146 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q144 q145
       have q147 := RankCircuits.Cash.Proof.preL q4 _ _ _ 64 (@RankCircuits.Cash.Proof.epsL ℝ q16 q67)
       have q148 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q147 rfl
       have q149 := @RankCircuits.Cash.Proof.ajs ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 64 q67)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
       have q150 := Grains.Proof.invert _ _ _ _ _ q146 (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q66⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q111 rfl) q148 q149
       have q151 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q67 RankCircuits.Cash.Proof.eps q67 1 (@RankCircuits.Cash.Proof.epsR ℝ q16 q67)
       have q152 := @RankCircuits.Cash.Proof.preB ℝ _ q4 q67 q53 q76 64 1 q151
       have q153 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q152 (@Eq.refl Bool true)
       let q154 := RankCircuits.Cash.Proof.pre q4 1 q53
       have q155 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q16 q154) (@Eq.refl Bool true)
       let q156 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q154
       let q157 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q117
       have q158 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q155 q153 (@RankCircuits.Cash.Proof.aj ℝ q16 q156 q157)
       have q159 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q117 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q160 := @RankCircuits.Cash.Proof.left1 ℝ _ q116 q118 q157 RankCircuits.Cash.Proof.z q116 q159 (@RankCircuits.Cash.Proof.azr ℝ q16 q116)
       have q161 := @RankCircuits.Cash.Proof.right1 ℝ _ q156 q157 (RankCircuits.Cash.Proof.node q116 q118) q116 (RankCircuits.Cash.Proof.node q156 q116) q160 (@RankCircuits.Cash.Proof.aj ℝ q16 q156 q116)
       have q162 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.node q156 q116) (RankCircuits.Cash.Proof.node q129 q130)
       have q163 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q161 q162
       have q165 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q4 _ _ _ 1 q54) rfl
       have q166 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q4 q84 q26 _ 64 (@RankCircuits.Cash.Proof.preR ℝ _ q24 q84 _ q84 1
         (@RankCircuits.Cash.Proof.epsR ℝ q16 q84))) rfl
       let q167 := RankCircuits.Cash.Proof.pre q24 1 q84
       have q168 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 1 q58)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 64 q167))
       have q169 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q165 q166 q168
       have q170 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q4 q97 q26 _ 64 (@RankCircuits.Cash.Proof.preR ℝ _ q24 q97 _ q97 1
         (@RankCircuits.Cash.Proof.epsR ℝ q16 q97))) rfl
       have q171 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q4 q105 q26 _ 64 (@RankCircuits.Cash.Proof.preR ℝ _ q24 q105 _ q105 1
         (@RankCircuits.Cash.Proof.epsR ℝ q16 q105))) rfl
       let q172 := RankCircuits.Cash.Proof.pre q24 1 q97
       let q173 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 64 q172)
       let q174 := RankCircuits.Cash.Proof.pre q24 1 q105
       let q175 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 64 q174)
       have q176 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q170 q171 (@RankCircuits.Cash.Proof.aj ℝ q16 q173 q175)
       have q177 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q4 q73 q26 _ 65 (@RankCircuits.Cash.Proof.preR ℝ _ q24 q73 _ q73 1
         (@RankCircuits.Cash.Proof.epsR ℝ q16 q73))) rfl
       let q178 := RankCircuits.Cash.Proof.pre q24 1 q73
       let q179 := RankCircuits.Cash.Proof.pre q4 65 q178
       have q180 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q179) (RankCircuits.Cash.Proof.node q173 q175)
       have q181 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q177 q176 q180
       have q182 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q169 q181 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       have q184 := @RankCircuits.Cash.Proof.epsL ℝ q16 (RankCircuits.Cash.Proof.pre q4 65 RankCircuits.Cash.Proof.eps)
       have q185 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q184 rfl
       have q186 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q178 RankCircuits.Cash.Proof.eps q178 65 (@RankCircuits.Cash.Proof.epsR ℝ q16 q178)
       have q187 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q186 (@Eq.refl Bool true)
       have q188 := @RankCircuits.Cash.Proof.ajs ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 65 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q179)
       have q189 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q185 q187 q188
       have q190 := RankCircuits.Cash.Proof.preL q24 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q16 q73)
       have q191 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q190 rfl
       have q192 := @RankCircuits.Cash.Proof.ajs ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q178) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
       have q193 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q16 q24) (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q24⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q47 rfl) q191 q192
       have q195 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q172 RankCircuits.Cash.Proof.eps q172 400 (@RankCircuits.Cash.Proof.epsR ℝ q16 q172)
       let q196 := RankCircuits.Cash.Proof.pre q8 400 RankCircuits.Cash.Proof.eps
       let q197 := RankCircuits.Cash.Proof.pre q8 400 q172
       have q198 := @RankCircuits.Cash.Proof.preL ℝ _ q4 q172 q196 q197 64 q195
       have q199 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q198 (@Eq.refl Bool true)
       have q200 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q174 RankCircuits.Cash.Proof.eps q174 400 (@RankCircuits.Cash.Proof.epsR ℝ q16 q174)
       let q201 := RankCircuits.Cash.Proof.pre q8 400 q174
       have q202 := @RankCircuits.Cash.Proof.preL ℝ _ q4 q174 q196 q201 64 q200
       have q203 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q202 (@Eq.refl Bool true)
       have q204 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q199 q203 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q205 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q58 RankCircuits.Cash.Proof.eps q58 400 (@RankCircuits.Cash.Proof.epsR ℝ q16 q58)
       let q206 := RankCircuits.Cash.Proof.pre q8 400 q58
       have q207 := @RankCircuits.Cash.Proof.preL ℝ _ q4 q58 q196 q206 1 q205
       have q208 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q207 (@Eq.refl Bool true)
       have q209 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q167 RankCircuits.Cash.Proof.eps q167 400 (@RankCircuits.Cash.Proof.epsR ℝ q16 q167)
       let q210 := RankCircuits.Cash.Proof.pre q8 400 q167
       have q211 := @RankCircuits.Cash.Proof.preL ℝ _ q4 q167 q196 q210 64 q209
       have q212 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q211 (@Eq.refl Bool true)
       have q213 := RankCircuits.Cash.Proof.preL q4 _ _ _ 65 (@RankCircuits.Cash.Proof.epsL ℝ q16 q196)
       have q214 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q213 rfl
       have q215 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 64 q210)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 65 q196))
       have q216 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q212 q214 q215
       have q217 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q208 q216 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q218 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q204 q217 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q220 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 2 1 q134) rfl
       have q221 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 1 1 q134) rfl
       have q222 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q8 _ (@RankCircuits.Cash.Proof.normAtom ℝ q16 q8)) q221
       have q223 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q222 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q8) q220
       have q224 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 3 3 q134) rfl
       have q225 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q223 q224
       have q226 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 6 6 q134) rfl
       have q227 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q225 q226
       have q228 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 12 12 q134) rfl
       have q229 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q227 q228
       have q230 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 24 1 q134) rfl
       have q231 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q229 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q8) q230
       have q232 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 25 25 q134) rfl
       have q233 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q231 q232
       have q234 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 50 50 q134) rfl
       have q235 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q233 q234
       have q236 := RankCircuits.Cash.Proof.preB q8 _ _ _ 100 100 q134
       have q237 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q236 rfl
       have q238 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q235 q237
       have q239 := RankCircuits.Cash.Proof.preB q8 _ _ _ 200 200 q134
       have q240 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q239 rfl
       have q241 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q238 q240
       have q242 := RankCircuits.Cash.Proof.preL q8 _ _ _ 400 (@RankCircuits.Cash.Proof.epsL ℝ q16 q97)
       have q243 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q242 rfl
       have q244 := @RankCircuits.Cash.Proof.ajs ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q8 400 q97)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
       have q245 := Grains.Proof.invert _ _ _ _ _ q241 (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q9⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q64 rfl) q243 q244
       have q246 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q4 _ q26 q197 64 (@RankCircuits.Cash.Proof.preL ℝ _ q8 q97 q26 q172 400
         (@RankCircuits.Cash.Proof.preR ℝ _ q24 q97 _ q97 1 (@RankCircuits.Cash.Proof.epsR ℝ q16 q97)))) rfl
       let q247 := RankCircuits.Cash.Proof.pre q4 64 q26
       have q248 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q16 q247) (@Eq.refl Bool true)
       have q249 := @RankCircuits.Cash.Proof.ajs ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q247) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 64 q197))
       have q250 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q248 q246 q249
       have q252 := Grains.Proof.pre_pos _ 60 _ (Grains.Proof.lower _ _ _ q13 q14) Grains.Proof.eps_pos
       have q253 := @RankCircuits.Cash.Proof.preB ℝ _ q4 q206 RankCircuits.Cash.Proof.eps q206 1 60 (@RankCircuits.Cash.Proof.epsR ℝ q16 q206)
       have q254 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q253 (@Eq.refl Bool true)
       have q255 := RankCircuits.Cash.Proof.preB q4 _ _ _ 64 60 (@RankCircuits.Cash.Proof.epsR ℝ q16 q26)
       have q256 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q255 rfl
       let q257 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 61 q206)
       let q258 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 124 q26)
       have q259 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q254 q256 (@RankCircuits.Cash.Proof.ajs ℝ q16 q257 q258)
       have q260 := @RankCircuits.Cash.Proof.preB ℝ _ q4 q210 RankCircuits.Cash.Proof.eps q210 64 60 (@RankCircuits.Cash.Proof.epsR ℝ q16 q210)
       have q261 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q260 (@Eq.refl Bool true)
       have q262 := RankCircuits.Cash.Proof.preB q4 _ _ _ 65 60 (@RankCircuits.Cash.Proof.epsR ℝ q16 q196)
       have q263 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q262 rfl
       let q264 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 124 q210)
       let q265 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 125 q196)
       have q266 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q261 q263 (@RankCircuits.Cash.Proof.ajs ℝ q16 q264 q265)
       have q267 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q259 q266 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q268 := @RankCircuits.Cash.Proof.preB ℝ _ q4 q201 RankCircuits.Cash.Proof.eps q201 64 60 (@RankCircuits.Cash.Proof.epsR ℝ q16 q201)
       have q269 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q268 (@Eq.refl Bool true)
       let q270 := RankCircuits.Cash.Proof.pre q4 124 q201
       let q271 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q258 q257) (RankCircuits.Cash.Proof.node q265 q264)
       have q272 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q270) q271
       have q273 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q269 q267 q272
       have q275 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 3 3 q134) rfl
       have q276 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 2 1 q134) rfl
       have q277 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q136 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q4) q276
       have q278 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q277 q275
       have q279 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 6 1 q134) rfl
       have q280 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q278 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q4) q279
       have q281 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 7 7 q134) rfl
       have q282 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q280 q281
       have q283 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 14 1 q134) rfl
       have q284 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q282 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q4) q283
       have q285 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 15 15 q134) rfl
       have q286 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q284 q285
       have q287 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 30 30 q134) rfl
       have q288 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q286 q287
       have q289 := RankCircuits.Cash.Proof.preL q4 _ _ _ 60 (@RankCircuits.Cash.Proof.epsL ℝ q16 q91)
       have q290 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q289 rfl
       have q291 := @RankCircuits.Cash.Proof.ajs ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 60 q91)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
       have q292 := Grains.Proof.invert _ _ _ _ _ q288 (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q7⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q252 rfl) q290 q291
       have q293 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q91 RankCircuits.Cash.Proof.eps q91 1 (@RankCircuits.Cash.Proof.epsR ℝ q16 q91)
       have q294 := @RankCircuits.Cash.Proof.preR ℝ _ q24 q91 q53 q105 1 q293
       have q295 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q91 q58 q174 400 q294
       have q296 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 60 64 q295) rfl
       let q297 := RankCircuits.Cash.Proof.pre q4 64 q206
       have q298 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q16 q297) (@Eq.refl Bool true)
       let q299 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q297
       have q300 := @RankCircuits.Cash.Proof.ajs ℝ q16 q299 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q270)
       have q301 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q298 q296 q300
       have q303 := RankCircuits.Cash.Proof.preB q4 _ _ _ 61 64 (@RankCircuits.Cash.Proof.epsL ℝ q16 q196)
       have q304 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q303 rfl
       have q305 := @RankCircuits.Cash.Proof.preB ℝ _ q4 RankCircuits.Cash.Proof.eps q210 q210 61 63 (@RankCircuits.Cash.Proof.epsL ℝ q16 q210)
       have q306 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q305 (@Eq.refl Bool true)
       have q307 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q304 q306 (@RankCircuits.Cash.Proof.aj ℝ q16 q265 q264)
       have q308 := RankCircuits.Cash.Proof.preB q4 _ _ _ 61 63 (@RankCircuits.Cash.Proof.epsL ℝ q16 q26)
       have q309 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q308 rfl
       have q310 := @RankCircuits.Cash.Proof.preL ℝ _ q4 RankCircuits.Cash.Proof.eps q206 q206 61 (@RankCircuits.Cash.Proof.epsL ℝ q16 q206)
       have q311 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q310 (@Eq.refl Bool true)
       have q312 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q309 q311 (@RankCircuits.Cash.Proof.aj ℝ q16 q258 q257)
       have q313 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q307 q312 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       have q314 := RankCircuits.Cash.Proof.preB q4 _ _ _ 61 3 (@RankCircuits.Cash.Proof.epsL ℝ q16 q206)
       have q315 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q314 rfl
       have q316 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q313 q315 (@RankCircuits.Cash.Proof.ajs ℝ q16 q271 q299)
       have q318 := Grains.Proof.pre_pos _ 500 _ q20 Grains.Proof.eps_pos
       have q319 := RankCircuits.Cash.Proof.preB q8 _ _ _ 400 500 q134
       have q320 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q4 _ _ _ 64 q319) rfl
       have q321 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q4 q210 _ _ 63 (@RankCircuits.Cash.Proof.preB ℝ _ q8 q167 _ q167 400 500
         (@RankCircuits.Cash.Proof.epsR ℝ q16 q167))) rfl
       let q322 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 64 (RankCircuits.Cash.Proof.pre q8 900 RankCircuits.Cash.Proof.eps))
       let q323 := RankCircuits.Cash.Proof.pre q4 63 (RankCircuits.Cash.Proof.pre q8 900 q167)
       let q324 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q323
       have q325 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q320 q321 (@RankCircuits.Cash.Proof.aj ℝ q16 q322 q324)
       have q326 := RankCircuits.Cash.Proof.preR q8 _ _ _ 500 (@RankCircuits.Cash.Proof.epsR ℝ q16 q26)
       have q327 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q4 _ _ _ 63 q326) rfl
       have q328 := RankCircuits.Cash.Proof.preB q8 _ _ _ 400 500 (@RankCircuits.Cash.Proof.epsR ℝ q16 q58)
       have q329 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q328 rfl
       let q330 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 63 q30)
       let q331 := RankCircuits.Cash.Proof.pre q8 900 q58
       let q332 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q331
       have q333 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q327 q329 (@RankCircuits.Cash.Proof.ajs ℝ q16 q330 q332)
       have q334 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q325 q333 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q335 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q4 _ _ _ 3 q328) rfl
       let q336 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 3 q331)
       have q337 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q322 q324) (RankCircuits.Cash.Proof.node q332 q330)) q336
       have q338 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q334 q335 q337
       let q340 := q8 ^ 500
       let q341 := RankCircuits.Cash.Proof.pre q340⁻¹ 1 RankCircuits.Cash.Proof.eps
       have q342 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q16 q341) (@Eq.refl Bool true)
       have q343 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q16) (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q340⁻¹)) q342
       have q344 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q16 1 q340) q343
       have q345 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q346 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q84
       have q347 := @RankCircuits.Cash.Proof.normNeg ℝ _ q3 q85 q346 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q3) q345
       let q348 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q341
       have q349 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q344 q347 (@RankCircuits.Cash.Proof.ajs ℝ q16 q348 q346)
       have q350 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q349 e
       have q351 := RankCircuits.Cash.Proof.preR q8 _ _ _ 500 (@RankCircuits.Cash.Proof.epsR ℝ q16 q84)
       have q352 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q351 rfl
       have q353 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q341 RankCircuits.Cash.Proof.eps q341 500 (@RankCircuits.Cash.Proof.epsR ℝ q16 q341)
       have q354 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q353 (@Eq.refl Bool true)
       let q355 := RankCircuits.Cash.Proof.pre q8 500 q341
       let q356 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q355
       have q357 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q8 500 q84)) q356
       have q358 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q352 q354 q357
       have q359 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q350 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q318 rfl) q358
       have q360 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 7 7 q134) rfl
       have q361 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 6 1 q134) rfl
       have q362 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q225 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q8) q361
       have q363 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q362 q360
       have q364 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 14 1 q134) rfl
       have q365 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q363 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q8) q364
       have q366 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 15 15 q134) rfl
       have q367 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q365 q366
       have q368 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 30 1 q134) rfl
       have q369 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q367 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q8) q368
       have q370 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 31 31 q134) rfl
       have q371 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q369 q370
       have q372 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 62 62 q134) rfl
       have q373 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q371 q372
       have q374 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 124 1 q134) rfl
       have q375 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q373 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q8) q374
       have q376 := RankCircuits.Cash.Proof.preB q8 _ _ _ 125 125 q134
       have q377 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q376 rfl
       have q378 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q375 q377
       have q379 := RankCircuits.Cash.Proof.preB q8 _ _ _ 250 250 q134
       have q380 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q379 rfl
       have q381 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q378 q380
       have q382 := RankCircuits.Cash.Proof.preL q8 _ _ _ 500 (@RankCircuits.Cash.Proof.epsL ℝ q16 q341)
       have q383 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q382 rfl
       have q384 := @RankCircuits.Cash.Proof.ajs ℝ q16 q356 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
       let q385 := RankCircuits.Cash.Proof.pre q8 500 RankCircuits.Cash.Proof.eps
       have q386 := Grains.Proof.invert q340 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q385) q348 q356 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q356) q381
         (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q340⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q318 rfl) q383 q384
       have q387 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q134 rfl
       have q388 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q16 q355) (@Eq.refl Bool true)
       have q389 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q355)
       have q390 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q387 q388 q389
       have q391 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q359 (RankCircuits.Cash.Proof.heqMul _ _ _ q386 q390) (@RankCircuits.Cash.Proof.both ℝ _ _ q356 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
         (@RankCircuits.Cash.Proof.cLeaf ℝ _ q355 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
       have q392 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q4 _ _ _ 63 (@RankCircuits.Cash.Proof.preB ℝ _ q8 q84 q26 q167 500 400
         (@RankCircuits.Cash.Proof.preR ℝ _ q24 q84 _ q84 1 (@RankCircuits.Cash.Proof.epsR ℝ q16 q84)))) rfl
       let q393 := RankCircuits.Cash.Proof.pre q4 63 (RankCircuits.Cash.Proof.pre q8 400 q26)
       have q394 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q16 q393) (@Eq.refl Bool true)
       let q395 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q393
       let q396 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q323
       have q397 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q394 q392 (@RankCircuits.Cash.Proof.ajs ℝ q16 q395 q396)
       have q398 := Grains.Proof.pos (⟨1, 0, 0⟩) _ (@Grains.Proof.pre_pos q4 63 _ (Grains.Proof.lower _ _ _ q13 q14) (@Grains.Proof.pre_pos q8 400 q26 q20 q47)) rfl
       have q399 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q391 q398 q397
       have q400 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q323 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q401 := @RankCircuits.Cash.Proof.left1 ℝ _ q322 q324 q396 RankCircuits.Cash.Proof.z q322 q400 (@RankCircuits.Cash.Proof.azr ℝ q16 q322)
       let q402 := RankCircuits.Cash.Proof.node q332 q395
       have q403 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q16 q332 q395) (@RankCircuits.Cash.Proof.aj ℝ q16 q402 q330)
       let q404 := RankCircuits.Cash.Proof.node q402 q330
       have q405 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q401 q403 (@RankCircuits.Cash.Proof.aj ℝ q16 q322 q404)
       have q406 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.node q322 q404) q336
       have q407 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q405 q406
       have q409 := @RankCircuits.Cash.Proof.preB ℝ _ q8 RankCircuits.Cash.Proof.eps q58 q58 400 500 (@RankCircuits.Cash.Proof.epsL ℝ q16 q58)
       have q410 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q409 (@Eq.refl Bool true)
       have q411 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q4 q196 q26 _ 63 (@RankCircuits.Cash.Proof.preL ℝ _ q8 _ q26 q26 400
         (@RankCircuits.Cash.Proof.epsL ℝ q16 q26))) rfl
       have q412 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q410 q411 (@RankCircuits.Cash.Proof.aj ℝ q16 q332 q395)
       have q413 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q4 q196 _ q30 63 (@RankCircuits.Cash.Proof.preB ℝ _ q8 _ q26 q26 400 100
         (@RankCircuits.Cash.Proof.epsL ℝ q16 q26))) rfl
       have q414 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q412 q413 (@RankCircuits.Cash.Proof.aj ℝ q16 q402 q330)
       have q415 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q4 _ _ _ 64 q319) rfl
       have q416 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q415 q414 (@RankCircuits.Cash.Proof.aj ℝ q16 q322 q404)
       have q417 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q4 _ _ _ 3 q409) rfl
       have q418 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q416 q417 q406
       have q420 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q59 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       let q421 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 63 q26)
       have q422 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q420 (@RankCircuits.Cash.Proof.azl ℝ q16 q421)
       let q423 := RankCircuits.Cash.Proof.pre q8 100 q26
       let q424 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 63 q423)
       have q425 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q422 (@RankCircuits.Cash.Proof.aj ℝ q16 q421 q424)
       let q426 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 64 q385)
       let q427 := RankCircuits.Cash.Proof.node q421 q424
       have q428 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q425 (@RankCircuits.Cash.Proof.aj ℝ q16 q426 q427)
       have q429 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q430 := @RankCircuits.Cash.Proof.azr ℝ q16 (RankCircuits.Cash.Proof.node q426 q427)
       have q431 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q428 q429 q430
       have q433 := RankCircuits.Cash.Proof.preL q4 _ _ _ 63 (@RankCircuits.Cash.Proof.epsL ℝ q16 q423)
       have q434 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q433 rfl
       have q435 := RankCircuits.Cash.Proof.preL q4 _ _ _ 63 (@RankCircuits.Cash.Proof.epsL ℝ q16 q26)
       have q436 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q435 rfl
       have q437 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q434 q436 (@RankCircuits.Cash.Proof.ajs ℝ q16 q424 q421)
       have q438 := RankCircuits.Cash.Proof.preB q4 _ _ _ 63 1 (@RankCircuits.Cash.Proof.epsL ℝ q16 q385)
       have q439 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q438 rfl
       have q440 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q437 q439 (@RankCircuits.Cash.Proof.ajs ℝ q16 q427 q426)
       have q442 := Grains.Proof.step _ _ _ q19 (@Grains.Proof.head _ q8 1000000 _ (@Grains.Proof.tail q4 _ 64 _ q18)) 0 100 _ 100 q26 q26 q28 rfl
       have q443 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q13 q14) (Grains.Proof.head _ _ _ _ q18) 0 0 _ 100000000 q26 q423 q442 rfl
       have q444 := Grains.Proof.step _ _ _ q13 q14 0 0 _ 6400000000 q26 q423 q443 rfl
       have q445 := Grains.Proof.step _ _ _ q12 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 204800000000 q26 q423 q444 rfl
       have q446 := Grains.Proof.step _ _ _ q11 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 6553600000000 q26 q423 q445 rfl
       have q447 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q10 0 0 _ 6553600000000 q26 q423 q446 rfl
       let q448 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q423
       have q449 := Grains.Proof.repay 1000000 6553600000000 13 q26 q423 (RankCircuits.Cash.Proof.node q448 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q26))
         (Grains.Proof.b_one 1000000 rfl) q447 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       have q450 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q16 q423) rfl
       have q451 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q16 q26) rfl
       let q452 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q423
       let q453 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q26
       have q454 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q450 q451 (@RankCircuits.Cash.Proof.aj ℝ q16 q452 q453)
       have q455 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q449 q39 q454
       have q456 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q21 q22) (Grains.Proof.head _ _ _ _ q23) 0 1 _ 1 _ _ (Grains.Proof.nil q24) rfl
       have q457 := Grains.Proof.step _ _ _ q21 q22 0 0 _ 1000000 RankCircuits.Cash.Proof.eps q26 q456 rfl
       have q458 := Grains.Proof.step _ _ _ q20 (@Grains.Proof.head q8 _ 1000000 _ (@Grains.Proof.tail _ q8 1000000 _ (@Grains.Proof.tail q4 _ 64 _ q18))) 0 0 _ 1000000000000 RankCircuits.Cash.Proof.eps q26 q457 rfl
       have q459 := Grains.Proof.step _ _ _ q19 (@Grains.Proof.head _ q8 1000000 _ (@Grains.Proof.tail q4 _ 64 _ q18)) 500 100 _ 999999999999999600 RankCircuits.Cash.Proof.eps q26 q458 rfl
       have q460 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q13 q14) (Grains.Proof.head _ _ _ _ q18) 0 0 _ 999999999999999600000000 q385 q423 q459 rfl
       have q461 := Grains.Proof.step _ _ _ q13 q14 1 0 _ 63999999999999974399999999 q385 q423 q460 rfl
       let q462 := RankCircuits.Cash.Proof.pre q4 1 q385
       have q463 := Grains.Proof.step _ _ _ q12 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2047999999999999180799999968 q462 q423 q461 rfl
       have q464 := Grains.Proof.step _ _ _ q11 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65535999999999973785599998976 q462 q423 q463 rfl
       have q465 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q10 0 0 _ 65535999999999973785599998976 q462 q423 q464 rfl
       have q466 := Grains.Proof.repay 1000000 65535999999999973785599998976 13 q462 q423 (RankCircuits.Cash.Proof.node q448 (RankCircuits.Cash.Proof.leaf
         ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q462)) (Grains.Proof.b_one 1000000 rfl) q465 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ q448)
       have q467 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q16 q462) rfl
       let q468 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q462
       have q469 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q450 q467 (@RankCircuits.Cash.Proof.aj ℝ q16 q452 q468)
       have q470 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q466 q39 q469
       have q471 := @RankCircuits.Cash.Proof.aLeaf ℝ q16 q423 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
       let q472 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q423
       have q473 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q471 (@RankCircuits.Cash.Proof.aj ℝ q16 q472 q453)
       have q474 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.node q472 q453) q468
       have q475 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q473 q474
       have q476 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q455 q470 q475
       have q477 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _
         (Grains.Proof.pre_pos _ 100 _ q20 q47) rfl
       have q478 := @RankCircuits.Cash.Proof.aLeaf ℝ q16 q423 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
       have q479 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q478 (@RankCircuits.Cash.Proof.aj ℝ q16 q448 q453)
       have q480 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.node q448 q453) q468
       have q481 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q479 q480
       have q482 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q476 q477 q481
       have q484 := fun (q1 : ¬q6 ≤ q2 + q5 / q7 + 1 / q9) => have q110 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q109 (@RankCircuits.Cash.Proof.negLE ℝ _ q6 _ q1) :);
         have q133 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q110 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q111 rfl) q132 :); have q164 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q133
         (RankCircuits.Cash.Proof.heqMul _ _ _ q150 q158) q163 :); have q183 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q164 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q47 rfl) q182 :);
         have q194 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q183 (RankCircuits.Cash.Proof.heqMul _ _ _ q193 q189) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
         (@RankCircuits.Cash.Proof.cLeaf ℝ _ q179 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
         (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q219 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q194 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q64 rfl) q218 :);
         have q251 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q219 (RankCircuits.Cash.Proof.heqMul _ _ _ q245 q250) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
         (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
         (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q274 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q251 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q252 rfl) q273 :);
         have q302 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q274 (RankCircuits.Cash.Proof.heqMul _ _ _ q292 q301) (@RankCircuits.Cash.Proof.left0 ℝ _ _ q271 _ q299 _
         (@RankCircuits.Cash.Proof.right0 ℝ _ _ q299 _ _ q299 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q270 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ q299)) (@RankCircuits.Cash.Proof.aj ℝ _ q299 q271)) :);
         have q317 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q65 rfl) q302 q316 :); have q339 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q317 (Grains.Proof.pos
         (⟨1, 0, 0⟩) _ q318 rfl) q338 :); have q408 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q339 q399 q407 :);
         have q419 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q64 rfl) q408 q418 :); have q432 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q63 q419 q431 :);
         have q441 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q15 rfl) q432 q440 :); have q483 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q441 q482
         (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q468 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ q448 q453 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q423 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q26 _ _
         (@Eq.refl Bool true)) q102) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q462 _ _ (@Eq.refl Bool true)) q102) :); (RankCircuits.Cash.Proof.hfalse q483 :)
       exact Classical.byContradiction q484)
  · rintro rfl
    refine le_trans (p.cold (A := Bundle.minusI (s.one _) (μ.portfolio f.input)) ?_ ?_) ?_
    · rw [Bundle.slots_minusI]; exact plenty.rich.prod rich
    · simpa only [_root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_eq, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.card_bag, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.port_seed, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.l_wrap, _root_.OAI.NumberTheory.EllipticRank.Inv.Coupon.slots_saw, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.slots_blueprint, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Stamp.l_one, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_mk, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_pi, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_read, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.slots_printBlock, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Fork.l_input, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusI, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Rename.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.l_portfolio, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_turn, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusK, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_diff, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Tape.slots_block, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_copies, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_noop, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_key, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_tap, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_fuse, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_c, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_ofBag, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_aux, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_proj, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_pi,Nat.cast_add,Nat.cast_one] using le_trans
        (add_comm _ _).le size
    · refine (h.image rfl).trans ?_
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := Wallet.fines x.w (Mask.portfolio μ (Catalog.Fork.input f)) true n
       let q3 : ℝ := Nat.cast P.s.G
       let q4 := Shape.vol (Shape.prod (Shape.Code.shape f.K) (Shape.Code.shape f.I))
       let q5 := s.rate + q2 + q3 * Scale.fee P.s q4
       let q6 := q3 ^ 60
       let q7 : ℝ := Nat.cast (Scale.T P.s)
       let q8 := q7 ^ 400
       have q9 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
       have q10 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q9
       have q11 := Grains.Proof.lower _ _ _ q10 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
       have q12 := Grains.Proof.lower _ _ _ q11 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
       have q13 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
       have q14 := Grains.Proof.pre_pos _ 63 _ (Grains.Proof.lower _ _ _ q12 q13) Grains.Proof.eps_pos
       let q15 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       have q16 := @RankCircuits.Cash.Proof.certify _ q15 RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q4) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
         (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) nn
       have q17 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
       have q18 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q12 q13) (Grains.Proof.head _ _ _ _ q17)
       have q19 := Grains.Proof.lower _ _ _ q18 (@Grains.Proof.head _ q7 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q17))
       have q20 := Grains.Proof.lower _ _ _ q19 (@Grains.Proof.head q7 _ 1000000 _ (@Grains.Proof.tail _ q7 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q17)))
       have q21 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail q7 _ 1000000 _ (@Grains.Proof.tail _ q7 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q17)))
       have q22 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail q7 _ 1000000 _ (@Grains.Proof.tail _ q7 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q17)))
       let q23 := Scale.H P.s
       have q24 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q20 q21) (Grains.Proof.head _ _ _ _ q22) 1 1 _ 0 _ _ (Grains.Proof.nil q23) rfl
       let q25 := RankCircuits.Cash.Proof.pre q23 1 RankCircuits.Cash.Proof.eps
       have q26 := Grains.Proof.step _ _ _ q20 q21 0 0 _ 0 q25 q25 q24 rfl
       have q27 := Grains.Proof.step _ _ _ q19 (@Grains.Proof.head q7 _ 1000000 _ (@Grains.Proof.tail _ q7 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q17))) 0 0 _ 0 q25 q25 q26 rfl
       have q28 := Grains.Proof.step _ _ _ q18 (@Grains.Proof.head _ q7 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q17)) 500 500 _ 0 q25 q25 q27 rfl
       let q29 := RankCircuits.Cash.Proof.pre q7 500 q25
       have q30 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q12 q13) (Grains.Proof.head _ _ _ _ q17) 0 0 _ 0 q29 q29 q28 rfl
       have q31 := Grains.Proof.step _ _ _ q12 q13 0 3 _ 3 q29 q29 q30 rfl
       let q32 := RankCircuits.Cash.Proof.pre q3 3 q29
       have q33 := Grains.Proof.step _ _ _ q11 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 96 q29 q32 q31 rfl
       have q34 := Grains.Proof.step _ _ _ q10 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 3072 q29 q32 q33 rfl
       have q35 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q9 0 0 _ 3072 q29 q32 q34 rfl
       let q36 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q32
       have q37 := Grains.Proof.repay 1000000 3072 13 q29 q32 (RankCircuits.Cash.Proof.node q36 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q29))
         (Grains.Proof.b_one 1000000 rfl) q35 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       have q38 := @RankCircuits.Cash.Proof.hpos ℝ q15 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
       have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q32) rfl
       have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q29) rfl
       let q41 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q29
       have q42 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q32) q41
       have q43 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q39 q40 q42
       have q44 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q37 q38 q43
       have q45 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q20 q21) (Grains.Proof.head _ _ _ _ q22)
       have q46 := Grains.Proof.pre_pos _ 1 _ q45 Grains.Proof.eps_pos
       have q47 := Grains.Proof.pre_pos _ 3 _ (Grains.Proof.lower _ _ _ q12 q13) (Grains.Proof.pre_pos _ 500 _ q19 q46)
       have q48 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q47 rfl
       have q49 := @RankCircuits.Cash.Proof.aLeaf ℝ q15 q32 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
       have q50 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q49 (@RankCircuits.Cash.Proof.aj ℝ q15 q36 q41)
       have q51 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q44 q48 q50
       let q52 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
       have q53 := RankCircuits.Cash.Proof.preR q23 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q52)
       have q54 := RankCircuits.Cash.Proof.preR q3 _ _ _ 3 (RankCircuits.Cash.Proof.preR q7 _ _ _ 500 q53)
       have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
       have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q7 _ _ _ 500 q53) rfl
       let q57 := RankCircuits.Cash.Proof.pre q23 1 q52
       let q58 := RankCircuits.Cash.Proof.pre q7 500 q57
       let q59 := RankCircuits.Cash.Proof.pre q3 3 q58
       have q60 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q59) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q58)
       have q61 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q55 q56 q60
       have q62 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q16 q51 q61
       have q63 := Grains.Proof.pre_pos _ 400 _ q19 Grains.Proof.eps_pos
       have q64 := Grains.Proof.pre_pos _ 61 _ (Grains.Proof.lower _ _ _ q12 q13) Grains.Proof.eps_pos
       let q65 := q3 ^ 64
       let q66 := RankCircuits.Cash.Proof.pre q65⁻¹ 1 RankCircuits.Cash.Proof.eps
       have q67 := RankCircuits.Cash.Proof.preL q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q15 q66)
       have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q67 (@Eq.refl Bool true)
       have q69 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q4) (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q65⁻¹)) q68
       have q70 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q15 q4 q65) q69
       have q71 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q23⁻¹)) q70 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       let q72 := RankCircuits.Cash.Proof.pre q23⁻¹ 1 RankCircuits.Cash.Proof.eps
       have q73 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q15 q72)
       have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q73 rfl
       let q75 := RankCircuits.Cash.Proof.pre q4 1 q66
       have q76 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q15 q75)
       have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q76 (@Eq.refl Bool true)
       let q78 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 q72)
       let q79 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 q75)
       have q80 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q74 q77 (@RankCircuits.Cash.Proof.ajs ℝ q15 q78 q79)
       have q81 := RankCircuits.Cash.Proof.normMul _ (Scale.dust P.s + q4 / q65) _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q3) q71 q80
       let q82 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre s.rate 1 RankCircuits.Cash.Proof.eps)
       let q83 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
       let q84 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q83
       have q85 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 s.rate) (@RankCircuits.Cash.Proof.normAtom ℝ q15 q2) (@RankCircuits.Cash.Proof.aj ℝ q15 q82 q84)
       let q86 := RankCircuits.Cash.Proof.node q84 q79
       have q87 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q15 q84 q79) (@RankCircuits.Cash.Proof.aj ℝ q15 q82 q86)
       have q88 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q82 q86) q78
       have q89 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q85 q81 (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q87 q88)
       let q90 := RankCircuits.Cash.Proof.pre q6⁻¹ 1 RankCircuits.Cash.Proof.eps
       have q91 := RankCircuits.Cash.Proof.preL q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q15 q90)
       have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q91 (@Eq.refl Bool true)
       have q93 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q4) (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q6⁻¹)) q92
       have q94 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q15 q4 q6) q93
       have q95 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 s.rate) q94 (@RankCircuits.Cash.Proof.aj ℝ _ q82 _)
       let q96 := RankCircuits.Cash.Proof.pre q8⁻¹ 1 RankCircuits.Cash.Proof.eps
       have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q96) (@Eq.refl Bool true)
       have q98 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q15) (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q8⁻¹)) q97
       have q99 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q15 1 q8) q98
       have q100 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q95 q99 (@RankCircuits.Cash.Proof.left1 ℝ _ q82 _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ q82 _))
       have q101 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 (RankCircuits.Cash.Proof.pre s.rate 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q102 := @RankCircuits.Cash.Proof.azl ℝ q15 RankCircuits.Cash.Proof.z
       have q103 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q96 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q104 := RankCircuits.Cash.Proof.pre q4 1 q90
       have q105 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q104 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q106 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q103 q105 q102
       have q107 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q101 q106 q102
       have q108 := RankCircuits.Cash.Proof.normSub q5 _ _ _ _ q89 (RankCircuits.Cash.Proof.normNeg _ _ _ q100 q107) (@RankCircuits.Cash.Proof.both ℝ _ _ q78 _ _ q86 _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ q82 q86 _ _ q86 q101
         (@RankCircuits.Cash.Proof.azl ℝ _ q86)) (@RankCircuits.Cash.Proof.aj ℝ _ q78 _) (@RankCircuits.Cash.Proof.aj ℝ _ q86 _))
       have q110 := Grains.Proof.pre_pos _ 64 _ (Grains.Proof.lower _ _ _ q12 q13) Grains.Proof.eps_pos
       have q111 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q83 RankCircuits.Cash.Proof.eps q83 64 (@RankCircuits.Cash.Proof.epsR ℝ q15 q83)
       have q112 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q111 (@Eq.refl Bool true)
       have q113 := @RankCircuits.Cash.Proof.preB ℝ _ q3 q75 RankCircuits.Cash.Proof.eps q75 1 64 (@RankCircuits.Cash.Proof.epsR ℝ q15 q75)
       have q114 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q113 (@Eq.refl Bool true)
       let q115 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 64 q83)
       let q116 := RankCircuits.Cash.Proof.pre q3 65 q75
       let q117 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q116
       have q118 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q112 q114 (@RankCircuits.Cash.Proof.aj ℝ q15 q115 q117)
       have q119 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q96 RankCircuits.Cash.Proof.eps q96 64 (@RankCircuits.Cash.Proof.epsR ℝ q15 q96)
       have q120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q119 (@Eq.refl Bool true)
       have q121 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q104 RankCircuits.Cash.Proof.eps q104 64 (@RankCircuits.Cash.Proof.epsR ℝ q15 q104)
       have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q121 (@Eq.refl Bool true)
       let q123 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 64 q96)
       let q124 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 64 q104)
       have q125 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q120 q122 (@RankCircuits.Cash.Proof.aj ℝ q15 q123 q124)
       have q126 := RankCircuits.Cash.Proof.preB q3 _ _ _ 1 64 (@RankCircuits.Cash.Proof.epsR ℝ q15 q72)
       have q127 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q126 rfl
       let q128 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 65 q72)
       let q129 := RankCircuits.Cash.Proof.node q123 q124
       have q130 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q127 q125 (@RankCircuits.Cash.Proof.aj ℝ q15 q128 q129)
       have q131 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q118 q130 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q133 := @RankCircuits.Cash.Proof.epsL ℝ q15 RankCircuits.Cash.Proof.eps
       have q134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q133) rfl
       have q135 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q3)) q134
       have q136 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 2 q133) rfl
       have q137 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q135 q136
       have q138 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 4 4 q133) rfl
       have q139 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q137 q138
       have q140 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 8 8 q133) rfl
       have q141 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q139 q140
       have q142 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 16 16 q133) rfl
       have q143 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q141 q142
       have q144 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 32 32 q133) rfl
       have q145 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q143 q144
       have q146 := RankCircuits.Cash.Proof.preL q3 _ _ _ 64 (@RankCircuits.Cash.Proof.epsL ℝ q15 q66)
       have q147 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q146 rfl
       have q148 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 64 q66)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
       have q149 := Grains.Proof.invert _ _ _ _ _ q145 (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q65⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q110 rfl) q147 q148
       have q150 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q66 RankCircuits.Cash.Proof.eps q66 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q66)
       have q151 := @RankCircuits.Cash.Proof.preB ℝ _ q3 q66 q52 q75 64 1 q150
       have q152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q151 (@Eq.refl Bool true)
       let q153 := RankCircuits.Cash.Proof.pre q3 1 q52
       have q154 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q153) (@Eq.refl Bool true)
       let q155 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q153
       let q156 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q116
       have q157 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q154 q152 (@RankCircuits.Cash.Proof.aj ℝ q15 q155 q156)
       have q158 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q116 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q159 := @RankCircuits.Cash.Proof.left1 ℝ _ q115 q117 q156 RankCircuits.Cash.Proof.z q115 q158 (@RankCircuits.Cash.Proof.azr ℝ q15 q115)
       have q160 := @RankCircuits.Cash.Proof.right1 ℝ _ q155 q156 (RankCircuits.Cash.Proof.node q115 q117) q115 (RankCircuits.Cash.Proof.node q155 q115) q159 (@RankCircuits.Cash.Proof.aj ℝ q15 q155 q115)
       have q161 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q155 q115) (RankCircuits.Cash.Proof.node q128 q129)
       have q162 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q160 q161
       have q164 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q3 _ _ _ 1 q53) rfl
       have q165 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q3 q83 q25 _ 64 (@RankCircuits.Cash.Proof.preR ℝ _ q23 q83 _ q83 1
         (@RankCircuits.Cash.Proof.epsR ℝ q15 q83))) rfl
       let q166 := RankCircuits.Cash.Proof.pre q23 1 q83
       have q167 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 q57)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 64 q166))
       have q168 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q164 q165 q167
       have q169 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q3 q96 q25 _ 64 (@RankCircuits.Cash.Proof.preR ℝ _ q23 q96 _ q96 1
         (@RankCircuits.Cash.Proof.epsR ℝ q15 q96))) rfl
       have q170 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q3 q104 q25 _ 64 (@RankCircuits.Cash.Proof.preR ℝ _ q23 q104 _ q104 1
         (@RankCircuits.Cash.Proof.epsR ℝ q15 q104))) rfl
       let q171 := RankCircuits.Cash.Proof.pre q23 1 q96
       let q172 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 64 q171)
       let q173 := RankCircuits.Cash.Proof.pre q23 1 q104
       let q174 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 64 q173)
       have q175 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q169 q170 (@RankCircuits.Cash.Proof.aj ℝ q15 q172 q174)
       have q176 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q3 q72 q25 _ 65 (@RankCircuits.Cash.Proof.preR ℝ _ q23 q72 _ q72 1
         (@RankCircuits.Cash.Proof.epsR ℝ q15 q72))) rfl
       let q177 := RankCircuits.Cash.Proof.pre q23 1 q72
       let q178 := RankCircuits.Cash.Proof.pre q3 65 q177
       have q179 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q178) (RankCircuits.Cash.Proof.node q172 q174)
       have q180 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q176 q175 q179
       have q181 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q168 q180 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       have q183 := @RankCircuits.Cash.Proof.epsL ℝ q15 (RankCircuits.Cash.Proof.pre q3 65 RankCircuits.Cash.Proof.eps)
       have q184 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q183 rfl
       have q185 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q177 RankCircuits.Cash.Proof.eps q177 65 (@RankCircuits.Cash.Proof.epsR ℝ q15 q177)
       have q186 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q185 (@Eq.refl Bool true)
       have q187 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 65 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q178)
       have q188 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q184 q186 q187
       have q189 := RankCircuits.Cash.Proof.preL q23 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q15 q72)
       have q190 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q189 rfl
       have q191 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q177) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
       have q192 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q23) (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q23⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q46 rfl) q190 q191
       have q194 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q171 RankCircuits.Cash.Proof.eps q171 400 (@RankCircuits.Cash.Proof.epsR ℝ q15 q171)
       let q195 := RankCircuits.Cash.Proof.pre q7 400 RankCircuits.Cash.Proof.eps
       let q196 := RankCircuits.Cash.Proof.pre q7 400 q171
       have q197 := @RankCircuits.Cash.Proof.preL ℝ _ q3 q171 q195 q196 64 q194
       have q198 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q197 (@Eq.refl Bool true)
       have q199 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q173 RankCircuits.Cash.Proof.eps q173 400 (@RankCircuits.Cash.Proof.epsR ℝ q15 q173)
       let q200 := RankCircuits.Cash.Proof.pre q7 400 q173
       have q201 := @RankCircuits.Cash.Proof.preL ℝ _ q3 q173 q195 q200 64 q199
       have q202 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q201 (@Eq.refl Bool true)
       have q203 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q198 q202 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q204 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q57 RankCircuits.Cash.Proof.eps q57 400 (@RankCircuits.Cash.Proof.epsR ℝ q15 q57)
       let q205 := RankCircuits.Cash.Proof.pre q7 400 q57
       have q206 := @RankCircuits.Cash.Proof.preL ℝ _ q3 q57 q195 q205 1 q204
       have q207 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q206 (@Eq.refl Bool true)
       have q208 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q166 RankCircuits.Cash.Proof.eps q166 400 (@RankCircuits.Cash.Proof.epsR ℝ q15 q166)
       let q209 := RankCircuits.Cash.Proof.pre q7 400 q166
       have q210 := @RankCircuits.Cash.Proof.preL ℝ _ q3 q166 q195 q209 64 q208
       have q211 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q210 (@Eq.refl Bool true)
       have q212 := RankCircuits.Cash.Proof.preL q3 _ _ _ 65 (@RankCircuits.Cash.Proof.epsL ℝ q15 q195)
       have q213 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q212 rfl
       have q214 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 64 q209)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 65 q195))
       have q215 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q211 q213 q214
       have q216 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q207 q215 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q217 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q203 q216 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q219 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 2 1 q133) rfl
       have q220 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 1 1 q133) rfl
       have q221 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q7 _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q7)) q220
       have q222 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q221 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q7) q219
       have q223 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 3 3 q133) rfl
       have q224 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q222 q223
       have q225 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 6 6 q133) rfl
       have q226 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q224 q225
       have q227 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 12 12 q133) rfl
       have q228 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q226 q227
       have q229 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 24 1 q133) rfl
       have q230 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q228 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q7) q229
       have q231 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 25 25 q133) rfl
       have q232 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q230 q231
       have q233 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 50 50 q133) rfl
       have q234 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q232 q233
       have q235 := RankCircuits.Cash.Proof.preB q7 _ _ _ 100 100 q133
       have q236 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q235 rfl
       have q237 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q234 q236
       have q238 := RankCircuits.Cash.Proof.preB q7 _ _ _ 200 200 q133
       have q239 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q238 rfl
       have q240 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q237 q239
       have q241 := RankCircuits.Cash.Proof.preL q7 _ _ _ 400 (@RankCircuits.Cash.Proof.epsL ℝ q15 q96)
       have q242 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q241 rfl
       have q243 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 400 q96)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
       have q244 := Grains.Proof.invert _ _ _ _ _ q240 (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q8⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q63 rfl) q242 q243
       have q245 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q3 _ q25 q196 64 (@RankCircuits.Cash.Proof.preL ℝ _ q7 q96 q25 q171 400
         (@RankCircuits.Cash.Proof.preR ℝ _ q23 q96 _ q96 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q96)))) rfl
       let q246 := RankCircuits.Cash.Proof.pre q3 64 q25
       have q247 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q246) (@Eq.refl Bool true)
       have q248 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q246) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 64 q196))
       have q249 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q247 q245 q248
       have q251 := Grains.Proof.pre_pos _ 60 _ (Grains.Proof.lower _ _ _ q12 q13) Grains.Proof.eps_pos
       have q252 := @RankCircuits.Cash.Proof.preB ℝ _ q3 q205 RankCircuits.Cash.Proof.eps q205 1 60 (@RankCircuits.Cash.Proof.epsR ℝ q15 q205)
       have q253 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q252 (@Eq.refl Bool true)
       have q254 := RankCircuits.Cash.Proof.preB q3 _ _ _ 64 60 (@RankCircuits.Cash.Proof.epsR ℝ q15 q25)
       have q255 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q254 rfl
       let q256 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 61 q205)
       let q257 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 124 q25)
       have q258 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q253 q255 (@RankCircuits.Cash.Proof.ajs ℝ q15 q256 q257)
       have q259 := @RankCircuits.Cash.Proof.preB ℝ _ q3 q209 RankCircuits.Cash.Proof.eps q209 64 60 (@RankCircuits.Cash.Proof.epsR ℝ q15 q209)
       have q260 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q259 (@Eq.refl Bool true)
       have q261 := RankCircuits.Cash.Proof.preB q3 _ _ _ 65 60 (@RankCircuits.Cash.Proof.epsR ℝ q15 q195)
       have q262 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q261 rfl
       let q263 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 124 q209)
       let q264 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 125 q195)
       have q265 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q260 q262 (@RankCircuits.Cash.Proof.ajs ℝ q15 q263 q264)
       have q266 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q258 q265 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q267 := @RankCircuits.Cash.Proof.preB ℝ _ q3 q200 RankCircuits.Cash.Proof.eps q200 64 60 (@RankCircuits.Cash.Proof.epsR ℝ q15 q200)
       have q268 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q267 (@Eq.refl Bool true)
       let q269 := RankCircuits.Cash.Proof.pre q3 124 q200
       let q270 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q257 q256) (RankCircuits.Cash.Proof.node q264 q263)
       have q271 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q269) q270
       have q272 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q268 q266 q271
       have q274 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 3 3 q133) rfl
       have q275 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 1 q133) rfl
       have q276 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q135 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q3) q275
       have q277 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q276 q274
       have q278 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 6 1 q133) rfl
       have q279 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q277 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q3) q278
       have q280 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 7 7 q133) rfl
       have q281 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q279 q280
       have q282 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 14 1 q133) rfl
       have q283 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q281 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q3) q282
       have q284 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 15 15 q133) rfl
       have q285 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q283 q284
       have q286 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 30 30 q133) rfl
       have q287 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q285 q286
       have q288 := RankCircuits.Cash.Proof.preL q3 _ _ _ 60 (@RankCircuits.Cash.Proof.epsL ℝ q15 q90)
       have q289 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q288 rfl
       have q290 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 60 q90)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
       have q291 := Grains.Proof.invert _ _ _ _ _ q287 (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q6⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q251 rfl) q289 q290
       have q292 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q90 RankCircuits.Cash.Proof.eps q90 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q90)
       have q293 := @RankCircuits.Cash.Proof.preR ℝ _ q23 q90 q52 q104 1 q292
       have q294 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q90 q57 q173 400 q293
       have q295 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 60 64 q294) rfl
       let q296 := RankCircuits.Cash.Proof.pre q3 64 q205
       have q297 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q296) (@Eq.refl Bool true)
       let q298 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q296
       have q299 := @RankCircuits.Cash.Proof.ajs ℝ q15 q298 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q269)
       have q300 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q297 q295 q299
       have q302 := RankCircuits.Cash.Proof.preB q3 _ _ _ 61 64 (@RankCircuits.Cash.Proof.epsL ℝ q15 q195)
       have q303 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q302 rfl
       have q304 := @RankCircuits.Cash.Proof.preB ℝ _ q3 RankCircuits.Cash.Proof.eps q209 q209 61 63 (@RankCircuits.Cash.Proof.epsL ℝ q15 q209)
       have q305 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q304 (@Eq.refl Bool true)
       have q306 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q303 q305 (@RankCircuits.Cash.Proof.aj ℝ q15 q264 q263)
       have q307 := RankCircuits.Cash.Proof.preB q3 _ _ _ 61 63 (@RankCircuits.Cash.Proof.epsL ℝ q15 q25)
       have q308 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q307 rfl
       have q309 := @RankCircuits.Cash.Proof.preL ℝ _ q3 RankCircuits.Cash.Proof.eps q205 q205 61 (@RankCircuits.Cash.Proof.epsL ℝ q15 q205)
       have q310 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q309 (@Eq.refl Bool true)
       have q311 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q308 q310 (@RankCircuits.Cash.Proof.aj ℝ q15 q257 q256)
       have q312 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q306 q311 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       have q313 := RankCircuits.Cash.Proof.preB q3 _ _ _ 61 3 (@RankCircuits.Cash.Proof.epsL ℝ q15 q205)
       have q314 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q313 rfl
       have q315 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q312 q314 (@RankCircuits.Cash.Proof.ajs ℝ q15 q270 q298)
       have q317 := Grains.Proof.pre_pos _ 500 _ q19 Grains.Proof.eps_pos
       have q318 := RankCircuits.Cash.Proof.preB q7 _ _ _ 400 500 q133
       have q319 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q3 _ _ _ 64 q318) rfl
       have q320 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q3 q209 _ _ 63 (@RankCircuits.Cash.Proof.preB ℝ _ q7 q166 _ q166 400 500
         (@RankCircuits.Cash.Proof.epsR ℝ q15 q166))) rfl
       let q321 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 64 (RankCircuits.Cash.Proof.pre q7 900 RankCircuits.Cash.Proof.eps))
       let q322 := RankCircuits.Cash.Proof.pre q3 63 (RankCircuits.Cash.Proof.pre q7 900 q166)
       let q323 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q322
       have q324 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q319 q320 (@RankCircuits.Cash.Proof.aj ℝ q15 q321 q323)
       have q325 := RankCircuits.Cash.Proof.preR q7 _ _ _ 500 (@RankCircuits.Cash.Proof.epsR ℝ q15 q25)
       have q326 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q3 _ _ _ 63 q325) rfl
       have q327 := RankCircuits.Cash.Proof.preB q7 _ _ _ 400 500 (@RankCircuits.Cash.Proof.epsR ℝ q15 q57)
       have q328 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q327 rfl
       let q329 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 63 q29)
       let q330 := RankCircuits.Cash.Proof.pre q7 900 q57
       let q331 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q330
       have q332 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q326 q328 (@RankCircuits.Cash.Proof.ajs ℝ q15 q329 q331)
       have q333 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q324 q332 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q334 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q3 _ _ _ 3 q327) rfl
       let q335 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 3 q330)
       have q336 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q321 q323) (RankCircuits.Cash.Proof.node q331 q329)) q335
       have q337 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q333 q334 q336
       let q339 := q7 ^ 500
       let q340 := RankCircuits.Cash.Proof.pre q339⁻¹ 1 RankCircuits.Cash.Proof.eps
       have q341 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q340) (@Eq.refl Bool true)
       have q342 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q15) (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q339⁻¹)) q341
       have q343 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q15 1 q339) q342
       have q344 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q83 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q345 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q83
       have q346 := @RankCircuits.Cash.Proof.normNeg ℝ _ q2 q84 q345 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q2) q344
       let q347 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q340
       have q348 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q343 q346 (@RankCircuits.Cash.Proof.ajs ℝ q15 q347 q345)
       have q349 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q348 e
       have q350 := RankCircuits.Cash.Proof.preR q7 _ _ _ 500 (@RankCircuits.Cash.Proof.epsR ℝ q15 q83)
       have q351 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q350 rfl
       have q352 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q340 RankCircuits.Cash.Proof.eps q340 500 (@RankCircuits.Cash.Proof.epsR ℝ q15 q340)
       have q353 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q352 (@Eq.refl Bool true)
       let q354 := RankCircuits.Cash.Proof.pre q7 500 q340
       let q355 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q354
       have q356 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q7 500 q83)) q355
       have q357 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q351 q353 q356
       have q358 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q349 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q317 rfl) q357
       have q359 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 7 7 q133) rfl
       have q360 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 6 1 q133) rfl
       have q361 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q224 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q7) q360
       have q362 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q361 q359
       have q363 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 14 1 q133) rfl
       have q364 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q362 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q7) q363
       have q365 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 15 15 q133) rfl
       have q366 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q364 q365
       have q367 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 30 1 q133) rfl
       have q368 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q366 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q7) q367
       have q369 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 31 31 q133) rfl
       have q370 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q368 q369
       have q371 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 62 62 q133) rfl
       have q372 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q370 q371
       have q373 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 124 1 q133) rfl
       have q374 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q372 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q7) q373
       have q375 := RankCircuits.Cash.Proof.preB q7 _ _ _ 125 125 q133
       have q376 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q375 rfl
       have q377 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q374 q376
       have q378 := RankCircuits.Cash.Proof.preB q7 _ _ _ 250 250 q133
       have q379 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q378 rfl
       have q380 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q377 q379
       have q381 := RankCircuits.Cash.Proof.preL q7 _ _ _ 500 (@RankCircuits.Cash.Proof.epsL ℝ q15 q340)
       have q382 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q381 rfl
       have q383 := @RankCircuits.Cash.Proof.ajs ℝ q15 q355 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
       let q384 := RankCircuits.Cash.Proof.pre q7 500 RankCircuits.Cash.Proof.eps
       have q385 := Grains.Proof.invert q339 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q384) q347 q355 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q355) q380
         (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q339⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q317 rfl) q382 q383
       have q386 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q133 rfl
       have q387 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q354) (@Eq.refl Bool true)
       have q388 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q354)
       have q389 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q386 q387 q388
       have q390 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q358 (RankCircuits.Cash.Proof.heqMul _ _ _ q385 q389) (@RankCircuits.Cash.Proof.both ℝ _ _ q355 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
         (@RankCircuits.Cash.Proof.cLeaf ℝ _ q354 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
       have q391 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q3 _ _ _ 63 (@RankCircuits.Cash.Proof.preB ℝ _ q7 q83 q25 q166 500 400
         (@RankCircuits.Cash.Proof.preR ℝ _ q23 q83 _ q83 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q83)))) rfl
       let q392 := RankCircuits.Cash.Proof.pre q3 63 (RankCircuits.Cash.Proof.pre q7 400 q25)
       have q393 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q392) (@Eq.refl Bool true)
       let q394 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q392
       let q395 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q322
       have q396 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q393 q391 (@RankCircuits.Cash.Proof.ajs ℝ q15 q394 q395)
       have q397 := Grains.Proof.pos (⟨1, 0, 0⟩) _ (@Grains.Proof.pre_pos q3 63 _ (Grains.Proof.lower _ _ _ q12 q13) (@Grains.Proof.pre_pos q7 400 q25 q19 q46)) rfl
       have q398 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q390 q397 q396
       have q399 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q322 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q400 := @RankCircuits.Cash.Proof.left1 ℝ _ q321 q323 q395 RankCircuits.Cash.Proof.z q321 q399 (@RankCircuits.Cash.Proof.azr ℝ q15 q321)
       let q401 := RankCircuits.Cash.Proof.node q331 q394
       have q402 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q15 q331 q394) (@RankCircuits.Cash.Proof.aj ℝ q15 q401 q329)
       let q403 := RankCircuits.Cash.Proof.node q401 q329
       have q404 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q400 q402 (@RankCircuits.Cash.Proof.aj ℝ q15 q321 q403)
       have q405 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q321 q403) q335
       have q406 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q404 q405
       have q408 := @RankCircuits.Cash.Proof.preB ℝ _ q7 RankCircuits.Cash.Proof.eps q57 q57 400 500 (@RankCircuits.Cash.Proof.epsL ℝ q15 q57)
       have q409 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q408 (@Eq.refl Bool true)
       have q410 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q3 q195 q25 _ 63 (@RankCircuits.Cash.Proof.preL ℝ _ q7 _ q25 q25 400
         (@RankCircuits.Cash.Proof.epsL ℝ q15 q25))) rfl
       have q411 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q409 q410 (@RankCircuits.Cash.Proof.aj ℝ q15 q331 q394)
       have q412 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q3 q195 _ q29 63 (@RankCircuits.Cash.Proof.preB ℝ _ q7 _ q25 q25 400 100
         (@RankCircuits.Cash.Proof.epsL ℝ q15 q25))) rfl
       have q413 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q411 q412 (@RankCircuits.Cash.Proof.aj ℝ q15 q401 q329)
       have q414 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q3 _ _ _ 64 q318) rfl
       have q415 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q414 q413 (@RankCircuits.Cash.Proof.aj ℝ q15 q321 q403)
       have q416 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q3 _ _ _ 3 q408) rfl
       have q417 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q415 q416 q405
       have q419 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       let q420 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 63 q25)
       have q421 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q419 (@RankCircuits.Cash.Proof.azl ℝ q15 q420)
       let q422 := RankCircuits.Cash.Proof.pre q7 100 q25
       let q423 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 63 q422)
       have q424 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q421 (@RankCircuits.Cash.Proof.aj ℝ q15 q420 q423)
       let q425 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 64 q384)
       let q426 := RankCircuits.Cash.Proof.node q420 q423
       have q427 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q424 (@RankCircuits.Cash.Proof.aj ℝ q15 q425 q426)
       have q428 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q429 := @RankCircuits.Cash.Proof.azr ℝ q15 (RankCircuits.Cash.Proof.node q425 q426)
       have q430 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q427 q428 q429
       have q432 := RankCircuits.Cash.Proof.preL q3 _ _ _ 63 (@RankCircuits.Cash.Proof.epsL ℝ q15 q422)
       have q433 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q432 rfl
       have q434 := RankCircuits.Cash.Proof.preL q3 _ _ _ 63 (@RankCircuits.Cash.Proof.epsL ℝ q15 q25)
       have q435 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q434 rfl
       have q436 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q433 q435 (@RankCircuits.Cash.Proof.ajs ℝ q15 q423 q420)
       have q437 := RankCircuits.Cash.Proof.preB q3 _ _ _ 63 1 (@RankCircuits.Cash.Proof.epsL ℝ q15 q384)
       have q438 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q437 rfl
       have q439 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q436 q438 (@RankCircuits.Cash.Proof.ajs ℝ q15 q426 q425)
       have q441 := Grains.Proof.step _ _ _ q18 (@Grains.Proof.head _ q7 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q17)) 0 100 _ 100 q25 q25 q27 rfl
       have q442 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q12 q13) (Grains.Proof.head _ _ _ _ q17) 0 0 _ 100000000 q25 q422 q441 rfl
       have q443 := Grains.Proof.step _ _ _ q12 q13 0 0 _ 6400000000 q25 q422 q442 rfl
       have q444 := Grains.Proof.step _ _ _ q11 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 204800000000 q25 q422 q443 rfl
       have q445 := Grains.Proof.step _ _ _ q10 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 6553600000000 q25 q422 q444 rfl
       have q446 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q9 0 0 _ 6553600000000 q25 q422 q445 rfl
       let q447 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q422
       have q448 := Grains.Proof.repay 1000000 6553600000000 13 q25 q422 (RankCircuits.Cash.Proof.node q447 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q25))
         (Grains.Proof.b_one 1000000 rfl) q446 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       have q449 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q422) rfl
       have q450 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q25) rfl
       let q451 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q422
       let q452 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q25
       have q453 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q449 q450 (@RankCircuits.Cash.Proof.aj ℝ q15 q451 q452)
       have q454 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q448 q38 q453
       have q455 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q20 q21) (Grains.Proof.head _ _ _ _ q22) 0 1 _ 1 _ _ (Grains.Proof.nil q23) rfl
       have q456 := Grains.Proof.step _ _ _ q20 q21 0 0 _ 1000000 RankCircuits.Cash.Proof.eps q25 q455 rfl
       have q457 := Grains.Proof.step _ _ _ q19 (@Grains.Proof.head q7 _ 1000000 _ (@Grains.Proof.tail _ q7 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q17))) 0 0 _ 1000000000000 RankCircuits.Cash.Proof.eps q25 q456 rfl
       have q458 := Grains.Proof.step _ _ _ q18 (@Grains.Proof.head _ q7 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q17)) 500 100 _ 999999999999999600 RankCircuits.Cash.Proof.eps q25 q457 rfl
       have q459 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q12 q13) (Grains.Proof.head _ _ _ _ q17) 0 0 _ 999999999999999600000000 q384 q422 q458 rfl
       have q460 := Grains.Proof.step _ _ _ q12 q13 1 0 _ 63999999999999974399999999 q384 q422 q459 rfl
       let q461 := RankCircuits.Cash.Proof.pre q3 1 q384
       have q462 := Grains.Proof.step _ _ _ q11 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2047999999999999180799999968 q461 q422 q460 rfl
       have q463 := Grains.Proof.step _ _ _ q10 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65535999999999973785599998976 q461 q422 q462 rfl
       have q464 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q9 0 0 _ 65535999999999973785599998976 q461 q422 q463 rfl
       have q465 := Grains.Proof.repay 1000000 65535999999999973785599998976 13 q461 q422 (RankCircuits.Cash.Proof.node q447 (RankCircuits.Cash.Proof.leaf
         ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q461)) (Grains.Proof.b_one 1000000 rfl) q464 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ q447)
       have q466 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q461) rfl
       let q467 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q461
       have q468 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q449 q466 (@RankCircuits.Cash.Proof.aj ℝ q15 q451 q467)
       have q469 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q465 q38 q468
       have q470 := @RankCircuits.Cash.Proof.aLeaf ℝ q15 q422 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
       let q471 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q422
       have q472 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q470 (@RankCircuits.Cash.Proof.aj ℝ q15 q471 q452)
       have q473 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q471 q452) q467
       have q474 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q472 q473
       have q475 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q454 q469 q474
       have q476 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _
         (Grains.Proof.pre_pos _ 100 _ q19 q46) rfl
       have q477 := @RankCircuits.Cash.Proof.aLeaf ℝ q15 q422 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
       have q478 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q477 (@RankCircuits.Cash.Proof.aj ℝ q15 q447 q452)
       have q479 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q447 q452) q467
       have q480 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q478 q479
       have q481 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q475 q476 q480
       have q483 := fun (q1 : ¬q5 ≤ s.rate + q4 / q6 + 1 / q8) => have q109 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q108 (@RankCircuits.Cash.Proof.negLE ℝ _ q5 _ q1) :);
         have q132 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q109 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q110 rfl) q131 :); have q163 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q132
         (RankCircuits.Cash.Proof.heqMul _ _ _ q149 q157) q162 :); have q182 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q163 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q46 rfl) q181 :);
         have q193 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q182 (RankCircuits.Cash.Proof.heqMul _ _ _ q192 q188) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
         (@RankCircuits.Cash.Proof.cLeaf ℝ _ q178 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
         (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q218 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q193 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q63 rfl) q217 :);
         have q250 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q218 (RankCircuits.Cash.Proof.heqMul _ _ _ q244 q249) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
         (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
         (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q273 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q250 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q251 rfl) q272 :);
         have q301 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q273 (RankCircuits.Cash.Proof.heqMul _ _ _ q291 q300) (@RankCircuits.Cash.Proof.left0 ℝ _ _ q270 _ q298 _
         (@RankCircuits.Cash.Proof.right0 ℝ _ _ q298 _ _ q298 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q269 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ q298)) (@RankCircuits.Cash.Proof.aj ℝ _ q298 q270)) :);
         have q316 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q64 rfl) q301 q315 :); have q338 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q316 (Grains.Proof.pos
         (⟨1, 0, 0⟩) _ q317 rfl) q337 :); have q407 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q338 q398 q406 :);
         have q418 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q63 rfl) q407 q417 :); have q431 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q62 q418 q430 :);
         have q440 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q14 rfl) q431 q439 :); have q482 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q440 q481
         (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q467 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ q447 q452 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q422 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q25 _ _
         (@Eq.refl Bool true)) q102) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q461 _ _ (@Eq.refl Bool true)) q102) :); (RankCircuits.Cash.Proof.hfalse q482 :)
       exact Classical.byContradiction q483)

  · rintro rfl
    refine le_trans (p.wire (rich.prod plenty.rich) ?_) ((h.wire rfl).trans ?_)
    · simpa only [_root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_eq, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.card_bag, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.port_seed, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.l_wrap, _root_.OAI.NumberTheory.EllipticRank.Inv.Coupon.slots_saw, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.slots_blueprint, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Stamp.l_one, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_mk, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_pi, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_read, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.slots_printBlock, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Fork.l_input, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusI, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Rename.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.l_portfolio, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_turn, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusK, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_diff, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Tape.slots_block, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_copies, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_noop, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_key, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_tap, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_fuse, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_c, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_ofBag, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_aux, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_proj, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_pi,Nat.cast_add,Nat.cast_one] using size
    · (set_option backward.isDefEq.respectTransparency false in
       let q2 := Wallet.fines x.w (Mask.portfolio μ (Catalog.Fork.input f)) true n
       let q3 : ℝ := Nat.cast P.s.G
       let q4 := Shape.vol (Shape.prod (Shape.Code.shape f.K) (Shape.Code.shape f.I))
       let q5 := s.rate + q2 + q3 * Scale.fee P.s q4
       let q6 := q3 ^ 60
       let q7 : ℝ := Nat.cast (Scale.T P.s)
       let q8 := q7 ^ 400
       have q9 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
       have q10 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q9
       have q11 := Grains.Proof.lower _ _ _ q10 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
       have q12 := Grains.Proof.lower _ _ _ q11 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
       have q13 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
       have q14 := Grains.Proof.pre_pos _ 63 _ (Grains.Proof.lower _ _ _ q12 q13) Grains.Proof.eps_pos
       let q15 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       have q16 := @RankCircuits.Cash.Proof.certify _ q15 RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q4) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
         (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) nn
       have q17 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
       have q18 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q12 q13) (Grains.Proof.head _ _ _ _ q17)
       have q19 := Grains.Proof.lower _ _ _ q18 (@Grains.Proof.head _ q7 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q17))
       have q20 := Grains.Proof.lower _ _ _ q19 (@Grains.Proof.head q7 _ 1000000 _ (@Grains.Proof.tail _ q7 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q17)))
       have q21 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail q7 _ 1000000 _ (@Grains.Proof.tail _ q7 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q17)))
       have q22 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail q7 _ 1000000 _ (@Grains.Proof.tail _ q7 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q17)))
       let q23 := Scale.H P.s
       have q24 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q20 q21) (Grains.Proof.head _ _ _ _ q22) 1 1 _ 0 _ _ (Grains.Proof.nil q23) rfl
       let q25 := RankCircuits.Cash.Proof.pre q23 1 RankCircuits.Cash.Proof.eps
       have q26 := Grains.Proof.step _ _ _ q20 q21 0 0 _ 0 q25 q25 q24 rfl
       have q27 := Grains.Proof.step _ _ _ q19 (@Grains.Proof.head q7 _ 1000000 _ (@Grains.Proof.tail _ q7 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q17))) 0 0 _ 0 q25 q25 q26 rfl
       have q28 := Grains.Proof.step _ _ _ q18 (@Grains.Proof.head _ q7 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q17)) 500 500 _ 0 q25 q25 q27 rfl
       let q29 := RankCircuits.Cash.Proof.pre q7 500 q25
       have q30 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q12 q13) (Grains.Proof.head _ _ _ _ q17) 0 0 _ 0 q29 q29 q28 rfl
       have q31 := Grains.Proof.step _ _ _ q12 q13 0 3 _ 3 q29 q29 q30 rfl
       let q32 := RankCircuits.Cash.Proof.pre q3 3 q29
       have q33 := Grains.Proof.step _ _ _ q11 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 96 q29 q32 q31 rfl
       have q34 := Grains.Proof.step _ _ _ q10 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 3072 q29 q32 q33 rfl
       have q35 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q9 0 0 _ 3072 q29 q32 q34 rfl
       let q36 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q32
       have q37 := Grains.Proof.repay 1000000 3072 13 q29 q32 (RankCircuits.Cash.Proof.node q36 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q29))
         (Grains.Proof.b_one 1000000 rfl) q35 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       have q38 := @RankCircuits.Cash.Proof.hpos ℝ q15 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
       have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q32) rfl
       have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q29) rfl
       let q41 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q29
       have q42 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q32) q41
       have q43 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q39 q40 q42
       have q44 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q37 q38 q43
       have q45 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q20 q21) (Grains.Proof.head _ _ _ _ q22)
       have q46 := Grains.Proof.pre_pos _ 1 _ q45 Grains.Proof.eps_pos
       have q47 := Grains.Proof.pre_pos _ 3 _ (Grains.Proof.lower _ _ _ q12 q13) (Grains.Proof.pre_pos _ 500 _ q19 q46)
       have q48 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q47 rfl
       have q49 := @RankCircuits.Cash.Proof.aLeaf ℝ q15 q32 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
       have q50 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q49 (@RankCircuits.Cash.Proof.aj ℝ q15 q36 q41)
       have q51 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q44 q48 q50
       let q52 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
       have q53 := RankCircuits.Cash.Proof.preR q23 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q52)
       have q54 := RankCircuits.Cash.Proof.preR q3 _ _ _ 3 (RankCircuits.Cash.Proof.preR q7 _ _ _ 500 q53)
       have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
       have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q7 _ _ _ 500 q53) rfl
       let q57 := RankCircuits.Cash.Proof.pre q23 1 q52
       let q58 := RankCircuits.Cash.Proof.pre q7 500 q57
       let q59 := RankCircuits.Cash.Proof.pre q3 3 q58
       have q60 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q59) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q58)
       have q61 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q55 q56 q60
       have q62 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q16 q51 q61
       have q63 := Grains.Proof.pre_pos _ 400 _ q19 Grains.Proof.eps_pos
       have q64 := Grains.Proof.pre_pos _ 61 _ (Grains.Proof.lower _ _ _ q12 q13) Grains.Proof.eps_pos
       let q65 := q3 ^ 64
       let q66 := RankCircuits.Cash.Proof.pre q65⁻¹ 1 RankCircuits.Cash.Proof.eps
       have q67 := RankCircuits.Cash.Proof.preL q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q15 q66)
       have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q67 (@Eq.refl Bool true)
       have q69 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q4) (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q65⁻¹)) q68
       have q70 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q15 q4 q65) q69
       have q71 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q23⁻¹)) q70 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       let q72 := RankCircuits.Cash.Proof.pre q23⁻¹ 1 RankCircuits.Cash.Proof.eps
       have q73 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q15 q72)
       have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q73 rfl
       let q75 := RankCircuits.Cash.Proof.pre q4 1 q66
       have q76 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q15 q75)
       have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q76 (@Eq.refl Bool true)
       let q78 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 q72)
       let q79 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 q75)
       have q80 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q74 q77 (@RankCircuits.Cash.Proof.ajs ℝ q15 q78 q79)
       have q81 := RankCircuits.Cash.Proof.normMul _ (Scale.dust P.s + q4 / q65) _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q3) q71 q80
       let q82 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre s.rate 1 RankCircuits.Cash.Proof.eps)
       let q83 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
       let q84 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q83
       have q85 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 s.rate) (@RankCircuits.Cash.Proof.normAtom ℝ q15 q2) (@RankCircuits.Cash.Proof.aj ℝ q15 q82 q84)
       let q86 := RankCircuits.Cash.Proof.node q84 q79
       have q87 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q15 q84 q79) (@RankCircuits.Cash.Proof.aj ℝ q15 q82 q86)
       have q88 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q82 q86) q78
       have q89 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q85 q81 (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q87 q88)
       let q90 := RankCircuits.Cash.Proof.pre q6⁻¹ 1 RankCircuits.Cash.Proof.eps
       have q91 := RankCircuits.Cash.Proof.preL q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q15 q90)
       have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q91 (@Eq.refl Bool true)
       have q93 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q4) (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q6⁻¹)) q92
       have q94 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q15 q4 q6) q93
       have q95 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 s.rate) q94 (@RankCircuits.Cash.Proof.aj ℝ _ q82 _)
       let q96 := RankCircuits.Cash.Proof.pre q8⁻¹ 1 RankCircuits.Cash.Proof.eps
       have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q96) (@Eq.refl Bool true)
       have q98 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q15) (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q8⁻¹)) q97
       have q99 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q15 1 q8) q98
       have q100 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q95 q99 (@RankCircuits.Cash.Proof.left1 ℝ _ q82 _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ q82 _))
       have q101 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 (RankCircuits.Cash.Proof.pre s.rate 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q102 := @RankCircuits.Cash.Proof.azl ℝ q15 RankCircuits.Cash.Proof.z
       have q103 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q96 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q104 := RankCircuits.Cash.Proof.pre q4 1 q90
       have q105 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q104 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q106 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q103 q105 q102
       have q107 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q101 q106 q102
       have q108 := RankCircuits.Cash.Proof.normSub q5 _ _ _ _ q89 (RankCircuits.Cash.Proof.normNeg _ _ _ q100 q107) (@RankCircuits.Cash.Proof.both ℝ _ _ q78 _ _ q86 _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ q82 q86 _ _ q86 q101
         (@RankCircuits.Cash.Proof.azl ℝ _ q86)) (@RankCircuits.Cash.Proof.aj ℝ _ q78 _) (@RankCircuits.Cash.Proof.aj ℝ _ q86 _))
       have q110 := Grains.Proof.pre_pos _ 64 _ (Grains.Proof.lower _ _ _ q12 q13) Grains.Proof.eps_pos
       have q111 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q83 RankCircuits.Cash.Proof.eps q83 64 (@RankCircuits.Cash.Proof.epsR ℝ q15 q83)
       have q112 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q111 (@Eq.refl Bool true)
       have q113 := @RankCircuits.Cash.Proof.preB ℝ _ q3 q75 RankCircuits.Cash.Proof.eps q75 1 64 (@RankCircuits.Cash.Proof.epsR ℝ q15 q75)
       have q114 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q113 (@Eq.refl Bool true)
       let q115 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 64 q83)
       let q116 := RankCircuits.Cash.Proof.pre q3 65 q75
       let q117 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q116
       have q118 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q112 q114 (@RankCircuits.Cash.Proof.aj ℝ q15 q115 q117)
       have q119 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q96 RankCircuits.Cash.Proof.eps q96 64 (@RankCircuits.Cash.Proof.epsR ℝ q15 q96)
       have q120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q119 (@Eq.refl Bool true)
       have q121 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q104 RankCircuits.Cash.Proof.eps q104 64 (@RankCircuits.Cash.Proof.epsR ℝ q15 q104)
       have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q121 (@Eq.refl Bool true)
       let q123 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 64 q96)
       let q124 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 64 q104)
       have q125 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q120 q122 (@RankCircuits.Cash.Proof.aj ℝ q15 q123 q124)
       have q126 := RankCircuits.Cash.Proof.preB q3 _ _ _ 1 64 (@RankCircuits.Cash.Proof.epsR ℝ q15 q72)
       have q127 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q126 rfl
       let q128 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 65 q72)
       let q129 := RankCircuits.Cash.Proof.node q123 q124
       have q130 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q127 q125 (@RankCircuits.Cash.Proof.aj ℝ q15 q128 q129)
       have q131 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q118 q130 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q133 := @RankCircuits.Cash.Proof.epsL ℝ q15 RankCircuits.Cash.Proof.eps
       have q134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q133) rfl
       have q135 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q3)) q134
       have q136 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 2 q133) rfl
       have q137 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q135 q136
       have q138 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 4 4 q133) rfl
       have q139 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q137 q138
       have q140 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 8 8 q133) rfl
       have q141 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q139 q140
       have q142 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 16 16 q133) rfl
       have q143 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q141 q142
       have q144 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 32 32 q133) rfl
       have q145 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q143 q144
       have q146 := RankCircuits.Cash.Proof.preL q3 _ _ _ 64 (@RankCircuits.Cash.Proof.epsL ℝ q15 q66)
       have q147 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q146 rfl
       have q148 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 64 q66)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
       have q149 := Grains.Proof.invert _ _ _ _ _ q145 (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q65⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q110 rfl) q147 q148
       have q150 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q66 RankCircuits.Cash.Proof.eps q66 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q66)
       have q151 := @RankCircuits.Cash.Proof.preB ℝ _ q3 q66 q52 q75 64 1 q150
       have q152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q151 (@Eq.refl Bool true)
       let q153 := RankCircuits.Cash.Proof.pre q3 1 q52
       have q154 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q153) (@Eq.refl Bool true)
       let q155 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q153
       let q156 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q116
       have q157 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q154 q152 (@RankCircuits.Cash.Proof.aj ℝ q15 q155 q156)
       have q158 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q116 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q159 := @RankCircuits.Cash.Proof.left1 ℝ _ q115 q117 q156 RankCircuits.Cash.Proof.z q115 q158 (@RankCircuits.Cash.Proof.azr ℝ q15 q115)
       have q160 := @RankCircuits.Cash.Proof.right1 ℝ _ q155 q156 (RankCircuits.Cash.Proof.node q115 q117) q115 (RankCircuits.Cash.Proof.node q155 q115) q159 (@RankCircuits.Cash.Proof.aj ℝ q15 q155 q115)
       have q161 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q155 q115) (RankCircuits.Cash.Proof.node q128 q129)
       have q162 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q160 q161
       have q164 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q3 _ _ _ 1 q53) rfl
       have q165 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q3 q83 q25 _ 64 (@RankCircuits.Cash.Proof.preR ℝ _ q23 q83 _ q83 1
         (@RankCircuits.Cash.Proof.epsR ℝ q15 q83))) rfl
       let q166 := RankCircuits.Cash.Proof.pre q23 1 q83
       have q167 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 q57)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 64 q166))
       have q168 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q164 q165 q167
       have q169 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q3 q96 q25 _ 64 (@RankCircuits.Cash.Proof.preR ℝ _ q23 q96 _ q96 1
         (@RankCircuits.Cash.Proof.epsR ℝ q15 q96))) rfl
       have q170 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q3 q104 q25 _ 64 (@RankCircuits.Cash.Proof.preR ℝ _ q23 q104 _ q104 1
         (@RankCircuits.Cash.Proof.epsR ℝ q15 q104))) rfl
       let q171 := RankCircuits.Cash.Proof.pre q23 1 q96
       let q172 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 64 q171)
       let q173 := RankCircuits.Cash.Proof.pre q23 1 q104
       let q174 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 64 q173)
       have q175 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q169 q170 (@RankCircuits.Cash.Proof.aj ℝ q15 q172 q174)
       have q176 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q3 q72 q25 _ 65 (@RankCircuits.Cash.Proof.preR ℝ _ q23 q72 _ q72 1
         (@RankCircuits.Cash.Proof.epsR ℝ q15 q72))) rfl
       let q177 := RankCircuits.Cash.Proof.pre q23 1 q72
       let q178 := RankCircuits.Cash.Proof.pre q3 65 q177
       have q179 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q178) (RankCircuits.Cash.Proof.node q172 q174)
       have q180 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q176 q175 q179
       have q181 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q168 q180 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       have q183 := @RankCircuits.Cash.Proof.epsL ℝ q15 (RankCircuits.Cash.Proof.pre q3 65 RankCircuits.Cash.Proof.eps)
       have q184 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q183 rfl
       have q185 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q177 RankCircuits.Cash.Proof.eps q177 65 (@RankCircuits.Cash.Proof.epsR ℝ q15 q177)
       have q186 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q185 (@Eq.refl Bool true)
       have q187 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 65 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q178)
       have q188 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q184 q186 q187
       have q189 := RankCircuits.Cash.Proof.preL q23 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q15 q72)
       have q190 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q189 rfl
       have q191 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q177) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
       have q192 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q23) (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q23⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q46 rfl) q190 q191
       have q194 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q171 RankCircuits.Cash.Proof.eps q171 400 (@RankCircuits.Cash.Proof.epsR ℝ q15 q171)
       let q195 := RankCircuits.Cash.Proof.pre q7 400 RankCircuits.Cash.Proof.eps
       let q196 := RankCircuits.Cash.Proof.pre q7 400 q171
       have q197 := @RankCircuits.Cash.Proof.preL ℝ _ q3 q171 q195 q196 64 q194
       have q198 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q197 (@Eq.refl Bool true)
       have q199 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q173 RankCircuits.Cash.Proof.eps q173 400 (@RankCircuits.Cash.Proof.epsR ℝ q15 q173)
       let q200 := RankCircuits.Cash.Proof.pre q7 400 q173
       have q201 := @RankCircuits.Cash.Proof.preL ℝ _ q3 q173 q195 q200 64 q199
       have q202 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q201 (@Eq.refl Bool true)
       have q203 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q198 q202 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q204 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q57 RankCircuits.Cash.Proof.eps q57 400 (@RankCircuits.Cash.Proof.epsR ℝ q15 q57)
       let q205 := RankCircuits.Cash.Proof.pre q7 400 q57
       have q206 := @RankCircuits.Cash.Proof.preL ℝ _ q3 q57 q195 q205 1 q204
       have q207 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q206 (@Eq.refl Bool true)
       have q208 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q166 RankCircuits.Cash.Proof.eps q166 400 (@RankCircuits.Cash.Proof.epsR ℝ q15 q166)
       let q209 := RankCircuits.Cash.Proof.pre q7 400 q166
       have q210 := @RankCircuits.Cash.Proof.preL ℝ _ q3 q166 q195 q209 64 q208
       have q211 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q210 (@Eq.refl Bool true)
       have q212 := RankCircuits.Cash.Proof.preL q3 _ _ _ 65 (@RankCircuits.Cash.Proof.epsL ℝ q15 q195)
       have q213 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q212 rfl
       have q214 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 64 q209)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 65 q195))
       have q215 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q211 q213 q214
       have q216 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q207 q215 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q217 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q203 q216 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q219 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 2 1 q133) rfl
       have q220 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 1 1 q133) rfl
       have q221 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q7 _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q7)) q220
       have q222 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q221 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q7) q219
       have q223 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 3 3 q133) rfl
       have q224 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q222 q223
       have q225 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 6 6 q133) rfl
       have q226 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q224 q225
       have q227 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 12 12 q133) rfl
       have q228 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q226 q227
       have q229 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 24 1 q133) rfl
       have q230 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q228 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q7) q229
       have q231 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 25 25 q133) rfl
       have q232 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q230 q231
       have q233 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 50 50 q133) rfl
       have q234 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q232 q233
       have q235 := RankCircuits.Cash.Proof.preB q7 _ _ _ 100 100 q133
       have q236 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q235 rfl
       have q237 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q234 q236
       have q238 := RankCircuits.Cash.Proof.preB q7 _ _ _ 200 200 q133
       have q239 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q238 rfl
       have q240 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q237 q239
       have q241 := RankCircuits.Cash.Proof.preL q7 _ _ _ 400 (@RankCircuits.Cash.Proof.epsL ℝ q15 q96)
       have q242 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q241 rfl
       have q243 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 400 q96)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
       have q244 := Grains.Proof.invert _ _ _ _ _ q240 (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q8⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q63 rfl) q242 q243
       have q245 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q3 _ q25 q196 64 (@RankCircuits.Cash.Proof.preL ℝ _ q7 q96 q25 q171 400
         (@RankCircuits.Cash.Proof.preR ℝ _ q23 q96 _ q96 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q96)))) rfl
       let q246 := RankCircuits.Cash.Proof.pre q3 64 q25
       have q247 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q246) (@Eq.refl Bool true)
       have q248 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q246) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 64 q196))
       have q249 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q247 q245 q248
       have q251 := Grains.Proof.pre_pos _ 60 _ (Grains.Proof.lower _ _ _ q12 q13) Grains.Proof.eps_pos
       have q252 := @RankCircuits.Cash.Proof.preB ℝ _ q3 q205 RankCircuits.Cash.Proof.eps q205 1 60 (@RankCircuits.Cash.Proof.epsR ℝ q15 q205)
       have q253 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q252 (@Eq.refl Bool true)
       have q254 := RankCircuits.Cash.Proof.preB q3 _ _ _ 64 60 (@RankCircuits.Cash.Proof.epsR ℝ q15 q25)
       have q255 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q254 rfl
       let q256 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 61 q205)
       let q257 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 124 q25)
       have q258 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q253 q255 (@RankCircuits.Cash.Proof.ajs ℝ q15 q256 q257)
       have q259 := @RankCircuits.Cash.Proof.preB ℝ _ q3 q209 RankCircuits.Cash.Proof.eps q209 64 60 (@RankCircuits.Cash.Proof.epsR ℝ q15 q209)
       have q260 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q259 (@Eq.refl Bool true)
       have q261 := RankCircuits.Cash.Proof.preB q3 _ _ _ 65 60 (@RankCircuits.Cash.Proof.epsR ℝ q15 q195)
       have q262 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q261 rfl
       let q263 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 124 q209)
       let q264 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 125 q195)
       have q265 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q260 q262 (@RankCircuits.Cash.Proof.ajs ℝ q15 q263 q264)
       have q266 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q258 q265 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q267 := @RankCircuits.Cash.Proof.preB ℝ _ q3 q200 RankCircuits.Cash.Proof.eps q200 64 60 (@RankCircuits.Cash.Proof.epsR ℝ q15 q200)
       have q268 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q267 (@Eq.refl Bool true)
       let q269 := RankCircuits.Cash.Proof.pre q3 124 q200
       let q270 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q257 q256) (RankCircuits.Cash.Proof.node q264 q263)
       have q271 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q269) q270
       have q272 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q268 q266 q271
       have q274 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 3 3 q133) rfl
       have q275 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 1 q133) rfl
       have q276 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q135 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q3) q275
       have q277 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q276 q274
       have q278 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 6 1 q133) rfl
       have q279 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q277 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q3) q278
       have q280 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 7 7 q133) rfl
       have q281 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q279 q280
       have q282 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 14 1 q133) rfl
       have q283 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q281 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q3) q282
       have q284 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 15 15 q133) rfl
       have q285 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q283 q284
       have q286 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 30 30 q133) rfl
       have q287 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q285 q286
       have q288 := RankCircuits.Cash.Proof.preL q3 _ _ _ 60 (@RankCircuits.Cash.Proof.epsL ℝ q15 q90)
       have q289 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q288 rfl
       have q290 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 60 q90)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
       have q291 := Grains.Proof.invert _ _ _ _ _ q287 (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q6⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q251 rfl) q289 q290
       have q292 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q90 RankCircuits.Cash.Proof.eps q90 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q90)
       have q293 := @RankCircuits.Cash.Proof.preR ℝ _ q23 q90 q52 q104 1 q292
       have q294 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q90 q57 q173 400 q293
       have q295 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 60 64 q294) rfl
       let q296 := RankCircuits.Cash.Proof.pre q3 64 q205
       have q297 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q296) (@Eq.refl Bool true)
       let q298 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q296
       have q299 := @RankCircuits.Cash.Proof.ajs ℝ q15 q298 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q269)
       have q300 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q297 q295 q299
       have q302 := RankCircuits.Cash.Proof.preB q3 _ _ _ 61 64 (@RankCircuits.Cash.Proof.epsL ℝ q15 q195)
       have q303 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q302 rfl
       have q304 := @RankCircuits.Cash.Proof.preB ℝ _ q3 RankCircuits.Cash.Proof.eps q209 q209 61 63 (@RankCircuits.Cash.Proof.epsL ℝ q15 q209)
       have q305 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q304 (@Eq.refl Bool true)
       have q306 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q303 q305 (@RankCircuits.Cash.Proof.aj ℝ q15 q264 q263)
       have q307 := RankCircuits.Cash.Proof.preB q3 _ _ _ 61 63 (@RankCircuits.Cash.Proof.epsL ℝ q15 q25)
       have q308 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q307 rfl
       have q309 := @RankCircuits.Cash.Proof.preL ℝ _ q3 RankCircuits.Cash.Proof.eps q205 q205 61 (@RankCircuits.Cash.Proof.epsL ℝ q15 q205)
       have q310 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q309 (@Eq.refl Bool true)
       have q311 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q308 q310 (@RankCircuits.Cash.Proof.aj ℝ q15 q257 q256)
       have q312 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q306 q311 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       have q313 := RankCircuits.Cash.Proof.preB q3 _ _ _ 61 3 (@RankCircuits.Cash.Proof.epsL ℝ q15 q205)
       have q314 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q313 rfl
       have q315 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q312 q314 (@RankCircuits.Cash.Proof.ajs ℝ q15 q270 q298)
       have q317 := Grains.Proof.pre_pos _ 500 _ q19 Grains.Proof.eps_pos
       have q318 := RankCircuits.Cash.Proof.preB q7 _ _ _ 400 500 q133
       have q319 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q3 _ _ _ 64 q318) rfl
       have q320 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q3 q209 _ _ 63 (@RankCircuits.Cash.Proof.preB ℝ _ q7 q166 _ q166 400 500
         (@RankCircuits.Cash.Proof.epsR ℝ q15 q166))) rfl
       let q321 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 64 (RankCircuits.Cash.Proof.pre q7 900 RankCircuits.Cash.Proof.eps))
       let q322 := RankCircuits.Cash.Proof.pre q3 63 (RankCircuits.Cash.Proof.pre q7 900 q166)
       let q323 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q322
       have q324 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q319 q320 (@RankCircuits.Cash.Proof.aj ℝ q15 q321 q323)
       have q325 := RankCircuits.Cash.Proof.preR q7 _ _ _ 500 (@RankCircuits.Cash.Proof.epsR ℝ q15 q25)
       have q326 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q3 _ _ _ 63 q325) rfl
       have q327 := RankCircuits.Cash.Proof.preB q7 _ _ _ 400 500 (@RankCircuits.Cash.Proof.epsR ℝ q15 q57)
       have q328 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q327 rfl
       let q329 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 63 q29)
       let q330 := RankCircuits.Cash.Proof.pre q7 900 q57
       let q331 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q330
       have q332 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q326 q328 (@RankCircuits.Cash.Proof.ajs ℝ q15 q329 q331)
       have q333 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q324 q332 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q334 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q3 _ _ _ 3 q327) rfl
       let q335 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 3 q330)
       have q336 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q321 q323) (RankCircuits.Cash.Proof.node q331 q329)) q335
       have q337 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q333 q334 q336
       let q339 := q7 ^ 500
       let q340 := RankCircuits.Cash.Proof.pre q339⁻¹ 1 RankCircuits.Cash.Proof.eps
       have q341 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q340) (@Eq.refl Bool true)
       have q342 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q15) (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q339⁻¹)) q341
       have q343 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q15 1 q339) q342
       have q344 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q83 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q345 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q83
       have q346 := @RankCircuits.Cash.Proof.normNeg ℝ _ q2 q84 q345 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q2) q344
       let q347 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q340
       have q348 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q343 q346 (@RankCircuits.Cash.Proof.ajs ℝ q15 q347 q345)
       have q349 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q348 e
       have q350 := RankCircuits.Cash.Proof.preR q7 _ _ _ 500 (@RankCircuits.Cash.Proof.epsR ℝ q15 q83)
       have q351 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q350 rfl
       have q352 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q340 RankCircuits.Cash.Proof.eps q340 500 (@RankCircuits.Cash.Proof.epsR ℝ q15 q340)
       have q353 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q352 (@Eq.refl Bool true)
       let q354 := RankCircuits.Cash.Proof.pre q7 500 q340
       let q355 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q354
       have q356 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q7 500 q83)) q355
       have q357 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q351 q353 q356
       have q358 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q349 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q317 rfl) q357
       have q359 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 7 7 q133) rfl
       have q360 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 6 1 q133) rfl
       have q361 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q224 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q7) q360
       have q362 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q361 q359
       have q363 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 14 1 q133) rfl
       have q364 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q362 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q7) q363
       have q365 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 15 15 q133) rfl
       have q366 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q364 q365
       have q367 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 30 1 q133) rfl
       have q368 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q366 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q7) q367
       have q369 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 31 31 q133) rfl
       have q370 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q368 q369
       have q371 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 62 62 q133) rfl
       have q372 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q370 q371
       have q373 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 124 1 q133) rfl
       have q374 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q372 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q7) q373
       have q375 := RankCircuits.Cash.Proof.preB q7 _ _ _ 125 125 q133
       have q376 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q375 rfl
       have q377 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q374 q376
       have q378 := RankCircuits.Cash.Proof.preB q7 _ _ _ 250 250 q133
       have q379 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q378 rfl
       have q380 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q377 q379
       have q381 := RankCircuits.Cash.Proof.preL q7 _ _ _ 500 (@RankCircuits.Cash.Proof.epsL ℝ q15 q340)
       have q382 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q381 rfl
       have q383 := @RankCircuits.Cash.Proof.ajs ℝ q15 q355 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
       let q384 := RankCircuits.Cash.Proof.pre q7 500 RankCircuits.Cash.Proof.eps
       have q385 := Grains.Proof.invert q339 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q384) q347 q355 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q355) q380
         (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q339⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q317 rfl) q382 q383
       have q386 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q133 rfl
       have q387 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q354) (@Eq.refl Bool true)
       have q388 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q354)
       have q389 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q386 q387 q388
       have q390 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q358 (RankCircuits.Cash.Proof.heqMul _ _ _ q385 q389) (@RankCircuits.Cash.Proof.both ℝ _ _ q355 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
         (@RankCircuits.Cash.Proof.cLeaf ℝ _ q354 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
       have q391 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q3 _ _ _ 63 (@RankCircuits.Cash.Proof.preB ℝ _ q7 q83 q25 q166 500 400
         (@RankCircuits.Cash.Proof.preR ℝ _ q23 q83 _ q83 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q83)))) rfl
       let q392 := RankCircuits.Cash.Proof.pre q3 63 (RankCircuits.Cash.Proof.pre q7 400 q25)
       have q393 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q392) (@Eq.refl Bool true)
       let q394 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q392
       let q395 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q322
       have q396 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q393 q391 (@RankCircuits.Cash.Proof.ajs ℝ q15 q394 q395)
       have q397 := Grains.Proof.pos (⟨1, 0, 0⟩) _ (@Grains.Proof.pre_pos q3 63 _ (Grains.Proof.lower _ _ _ q12 q13) (@Grains.Proof.pre_pos q7 400 q25 q19 q46)) rfl
       have q398 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q390 q397 q396
       have q399 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q322 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q400 := @RankCircuits.Cash.Proof.left1 ℝ _ q321 q323 q395 RankCircuits.Cash.Proof.z q321 q399 (@RankCircuits.Cash.Proof.azr ℝ q15 q321)
       let q401 := RankCircuits.Cash.Proof.node q331 q394
       have q402 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q15 q331 q394) (@RankCircuits.Cash.Proof.aj ℝ q15 q401 q329)
       let q403 := RankCircuits.Cash.Proof.node q401 q329
       have q404 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q400 q402 (@RankCircuits.Cash.Proof.aj ℝ q15 q321 q403)
       have q405 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q321 q403) q335
       have q406 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q404 q405
       have q408 := @RankCircuits.Cash.Proof.preB ℝ _ q7 RankCircuits.Cash.Proof.eps q57 q57 400 500 (@RankCircuits.Cash.Proof.epsL ℝ q15 q57)
       have q409 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q408 (@Eq.refl Bool true)
       have q410 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q3 q195 q25 _ 63 (@RankCircuits.Cash.Proof.preL ℝ _ q7 _ q25 q25 400
         (@RankCircuits.Cash.Proof.epsL ℝ q15 q25))) rfl
       have q411 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q409 q410 (@RankCircuits.Cash.Proof.aj ℝ q15 q331 q394)
       have q412 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q3 q195 _ q29 63 (@RankCircuits.Cash.Proof.preB ℝ _ q7 _ q25 q25 400 100
         (@RankCircuits.Cash.Proof.epsL ℝ q15 q25))) rfl
       have q413 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q411 q412 (@RankCircuits.Cash.Proof.aj ℝ q15 q401 q329)
       have q414 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q3 _ _ _ 64 q318) rfl
       have q415 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q414 q413 (@RankCircuits.Cash.Proof.aj ℝ q15 q321 q403)
       have q416 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q3 _ _ _ 3 q408) rfl
       have q417 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q415 q416 q405
       have q419 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       let q420 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 63 q25)
       have q421 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q419 (@RankCircuits.Cash.Proof.azl ℝ q15 q420)
       let q422 := RankCircuits.Cash.Proof.pre q7 100 q25
       let q423 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 63 q422)
       have q424 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q421 (@RankCircuits.Cash.Proof.aj ℝ q15 q420 q423)
       let q425 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 64 q384)
       let q426 := RankCircuits.Cash.Proof.node q420 q423
       have q427 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q424 (@RankCircuits.Cash.Proof.aj ℝ q15 q425 q426)
       have q428 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q429 := @RankCircuits.Cash.Proof.azr ℝ q15 (RankCircuits.Cash.Proof.node q425 q426)
       have q430 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q427 q428 q429
       have q432 := RankCircuits.Cash.Proof.preL q3 _ _ _ 63 (@RankCircuits.Cash.Proof.epsL ℝ q15 q422)
       have q433 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q432 rfl
       have q434 := RankCircuits.Cash.Proof.preL q3 _ _ _ 63 (@RankCircuits.Cash.Proof.epsL ℝ q15 q25)
       have q435 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q434 rfl
       have q436 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q433 q435 (@RankCircuits.Cash.Proof.ajs ℝ q15 q423 q420)
       have q437 := RankCircuits.Cash.Proof.preB q3 _ _ _ 63 1 (@RankCircuits.Cash.Proof.epsL ℝ q15 q384)
       have q438 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q437 rfl
       have q439 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q436 q438 (@RankCircuits.Cash.Proof.ajs ℝ q15 q426 q425)
       have q441 := Grains.Proof.step _ _ _ q18 (@Grains.Proof.head _ q7 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q17)) 0 100 _ 100 q25 q25 q27 rfl
       have q442 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q12 q13) (Grains.Proof.head _ _ _ _ q17) 0 0 _ 100000000 q25 q422 q441 rfl
       have q443 := Grains.Proof.step _ _ _ q12 q13 0 0 _ 6400000000 q25 q422 q442 rfl
       have q444 := Grains.Proof.step _ _ _ q11 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 204800000000 q25 q422 q443 rfl
       have q445 := Grains.Proof.step _ _ _ q10 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 6553600000000 q25 q422 q444 rfl
       have q446 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q9 0 0 _ 6553600000000 q25 q422 q445 rfl
       let q447 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q422
       have q448 := Grains.Proof.repay 1000000 6553600000000 13 q25 q422 (RankCircuits.Cash.Proof.node q447 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q25))
         (Grains.Proof.b_one 1000000 rfl) q446 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       have q449 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q422) rfl
       have q450 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q25) rfl
       let q451 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q422
       let q452 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q25
       have q453 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q449 q450 (@RankCircuits.Cash.Proof.aj ℝ q15 q451 q452)
       have q454 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q448 q38 q453
       have q455 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q20 q21) (Grains.Proof.head _ _ _ _ q22) 0 1 _ 1 _ _ (Grains.Proof.nil q23) rfl
       have q456 := Grains.Proof.step _ _ _ q20 q21 0 0 _ 1000000 RankCircuits.Cash.Proof.eps q25 q455 rfl
       have q457 := Grains.Proof.step _ _ _ q19 (@Grains.Proof.head q7 _ 1000000 _ (@Grains.Proof.tail _ q7 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q17))) 0 0 _ 1000000000000 RankCircuits.Cash.Proof.eps q25 q456 rfl
       have q458 := Grains.Proof.step _ _ _ q18 (@Grains.Proof.head _ q7 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q17)) 500 100 _ 999999999999999600 RankCircuits.Cash.Proof.eps q25 q457 rfl
       have q459 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q12 q13) (Grains.Proof.head _ _ _ _ q17) 0 0 _ 999999999999999600000000 q384 q422 q458 rfl
       have q460 := Grains.Proof.step _ _ _ q12 q13 1 0 _ 63999999999999974399999999 q384 q422 q459 rfl
       let q461 := RankCircuits.Cash.Proof.pre q3 1 q384
       have q462 := Grains.Proof.step _ _ _ q11 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2047999999999999180799999968 q461 q422 q460 rfl
       have q463 := Grains.Proof.step _ _ _ q10 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65535999999999973785599998976 q461 q422 q462 rfl
       have q464 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q9 0 0 _ 65535999999999973785599998976 q461 q422 q463 rfl
       have q465 := Grains.Proof.repay 1000000 65535999999999973785599998976 13 q461 q422 (RankCircuits.Cash.Proof.node q447 (RankCircuits.Cash.Proof.leaf
         ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q461)) (Grains.Proof.b_one 1000000 rfl) q464 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ q447)
       have q466 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q461) rfl
       let q467 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q461
       have q468 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q449 q466 (@RankCircuits.Cash.Proof.aj ℝ q15 q451 q467)
       have q469 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q465 q38 q468
       have q470 := @RankCircuits.Cash.Proof.aLeaf ℝ q15 q422 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
       let q471 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q422
       have q472 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q470 (@RankCircuits.Cash.Proof.aj ℝ q15 q471 q452)
       have q473 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q471 q452) q467
       have q474 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q472 q473
       have q475 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q454 q469 q474
       have q476 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _
         (Grains.Proof.pre_pos _ 100 _ q19 q46) rfl
       have q477 := @RankCircuits.Cash.Proof.aLeaf ℝ q15 q422 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
       have q478 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q477 (@RankCircuits.Cash.Proof.aj ℝ q15 q447 q452)
       have q479 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q447 q452) q467
       have q480 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q478 q479
       have q481 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q475 q476 q480
       have q483 := fun (q1 : ¬q5 ≤ s.rate + q4 / q6 + 1 / q8) => have q109 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q108 (@RankCircuits.Cash.Proof.negLE ℝ _ q5 _ q1) :);
         have q132 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q109 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q110 rfl) q131 :); have q163 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q132
         (RankCircuits.Cash.Proof.heqMul _ _ _ q149 q157) q162 :); have q182 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q163 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q46 rfl) q181 :);
         have q193 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q182 (RankCircuits.Cash.Proof.heqMul _ _ _ q192 q188) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
         (@RankCircuits.Cash.Proof.cLeaf ℝ _ q178 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
         (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q218 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q193 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q63 rfl) q217 :);
         have q250 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q218 (RankCircuits.Cash.Proof.heqMul _ _ _ q244 q249) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
         (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
         (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q273 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q250 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q251 rfl) q272 :);
         have q301 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q273 (RankCircuits.Cash.Proof.heqMul _ _ _ q291 q300) (@RankCircuits.Cash.Proof.left0 ℝ _ _ q270 _ q298 _
         (@RankCircuits.Cash.Proof.right0 ℝ _ _ q298 _ _ q298 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q269 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ q298)) (@RankCircuits.Cash.Proof.aj ℝ _ q298 q270)) :);
         have q316 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q64 rfl) q301 q315 :); have q338 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q316 (Grains.Proof.pos
         (⟨1, 0, 0⟩) _ q317 rfl) q337 :); have q407 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q338 q398 q406 :);
         have q418 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q63 rfl) q407 q417 :); have q431 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q62 q418 q430 :);
         have q440 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q14 rfl) q431 q439 :); have q482 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q440 q481
         (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q467 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ q447 q452 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q422 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q25 _ _
         (@Eq.refl Bool true)) q102) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q461 _ _ (@Eq.refl Bool true)) q102) :); (RankCircuits.Cash.Proof.hfalse q482 :)
       exact Classical.byContradiction q483)

end Wallet.Production

set_option maxHeartbeats 4000000 in
/-- Mint one child at batch size 2u, under blueprint calmness.
Bound travel; also preserve exactly at radius 2u.
Get stamp certified in subsequent states under preservation and projection stability. -/
theorem Ready.mint (r : Ready C μ x d)
    (h : Feed C f) (b : Bool) (sf : x.Safe)
    (u : ℕ) (big : P.s.T ≤ u)
    (le : u * (P.s.T : ℝ) ≤ d) (low : u * (P.s.T : ℝ) ≤ P.s.H)
    (calm : Calm μ x (u * (P.s.T : ℝ)) (printBlock f b)) :
    ∃ y, x.Below (u * (P.s.T : ℝ)) y ∧
      x.w.Preserves (2*u) y.w (2*u) ∧
      ∃ s, ∀ z : State W, y.w.Preserves (2*u) z.w u →
        |x.value μ (printBlock f false) - z.value μ (printBlock f false)| ≤
          (P.s.F : ℝ)⁻¹ →
        Certified μ f b z u s := by
  have e := r.batch_fines h b sf u big le low calm
  let A := blueprint (μ.portfolio f.input) b
  have rich (m) : x.w.Rich d (A.copies m).slots :=
    rich_pi fun _ => r.fork h
  have size (m) (hm : m ≤ 2*u+2) :
      ((A.copies m).slots.size : ℝ) ≤ u * (P.s.M : ℝ)^2 := by
    simp only [Block.slots_copies,SlotList.size_pi,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,smul_eq_mul]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := SlotList.size (Block.slots A)
     let q3 : ℝ := Nat.cast P.s.M
     let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q5 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Scale.T P.s) u big
     have q6 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast u)
     have q7 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast (Scale.T P.s))
     let q8 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (Scale.T P.s)) 1 RankCircuits.Cash.Proof.eps
     have q9 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q10 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps
     have q11 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q10) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
     have q12 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q6 (RankCircuits.Cash.Proof.normNeg _ _ _ q7 q9) q11
     have q13 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
     have q14 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q13
     have q15 := Grains.Proof.lower _ _ _ q14 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
     have q16 := Grains.Proof.lower _ _ _ q15 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q17 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q18 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q19 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q16 q17) (Grains.Proof.head _ _ _ _ q18) 0 1 _ 1 _ _ (Grains.Proof.nil q3) rfl
     let q20 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
     have q21 := Grains.Proof.step _ _ _ q16 q17 0 0 _ 64 RankCircuits.Cash.Proof.eps q20 q19 rfl
     have q22 := Grains.Proof.step _ _ _ q15 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2048 RankCircuits.Cash.Proof.eps q20 q21 rfl
     have q23 := Grains.Proof.step _ _ _ q14 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65536 RankCircuits.Cash.Proof.eps q20 q22 rfl
     have q24 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 65536 RankCircuits.Cash.Proof.eps q20 q23 rfl
     let q25 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q20
     have q26 := Grains.Proof.repay 1000000 65536 13 RankCircuits.Cash.Proof.eps q20 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
       ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q25) (Grains.Proof.b_one 1000000 rfl) q24 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q27 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
     have q28 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
     have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨0, 2, 0⟩) q28 rfl
     have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q20) rfl
     have q31 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q20)
     have q32 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q29 q30 q31
     have q33 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q26 q27 q32
     have q34 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q16 q17) (Grains.Proof.head _ _ _ _ q18)
     have q35 := Grains.Proof.pre_pos _ 1 _ q34 Grains.Proof.eps_pos
     have q36 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q35 rfl
     have q37 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q25
     have q38 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q20 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
     have q39 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q33 q36 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q38 q37)
     have q40 := RankCircuits.Cash.Proof.preR q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q4 q10)
     have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
     have q42 := RankCircuits.Cash.Proof.preR q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q4 q8)
     have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q42 rfl
     let q44 := RankCircuits.Cash.Proof.pre q3 1 q10
     let q45 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q44
     let q46 := RankCircuits.Cash.Proof.pre q3 1 q8
     let q47 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q46
     have q48 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q41 q43 (@RankCircuits.Cash.Proof.aj ℝ q4 q45 q47)
     have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q10) rfl
     have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q8) rfl
     have q51 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q49 q50 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let q52 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q8
     let q53 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q10) q52
     have q54 := @RankCircuits.Cash.Proof.aj ℝ q4 q53 (RankCircuits.Cash.Proof.node q45 q47)
     have q55 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q51 q48 q54
     have q56 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q12 q5) q39 q55
     have q57 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast m)
     have q58 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast q2)
     let q59 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps
     have q60 := RankCircuits.Cash.Proof.preL (Nat.cast m) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q59)
     have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
     have q62 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q57 q58 q61
     have q63 := Eq.trans (@RankCircuits.Cash.Rules.castNatMul ℝ q4 m q2) q62
     have q64 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3)
     have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q28) rfl
     have q66 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q64 q65
     have q67 := RankCircuits.Cash.Proof.preR q3 _ _ _ 2 (@RankCircuits.Cash.Proof.epsR ℝ q4 q10)
     have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q67 rfl
     have q69 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q6 q66 q68
     let q70 := RankCircuits.Cash.Proof.pre q3 2 q10
     have q71 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q72 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q63 (RankCircuits.Cash.Proof.normNeg _ _ _ q69 q71) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q74 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
     have q75 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q74
     let q76 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast m) 1 RankCircuits.Cash.Proof.eps
     have q77 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q76)
     have q78 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q57 q75 q77
     have q79 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q78 (@RankCircuits.Cash.Rules.natNonneg ℝ q4 m)
     have q80 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q2 P.s.M (GoodFork.size (Feed.good h))
     have q81 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q82 := @RankCircuits.Cash.Proof.ajs ℝ q4 q25 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q59)
     have q83 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q58 q81) q82
     have q84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q60 rfl
     have q85 := RankCircuits.Cash.Proof.preR q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q4 q76)
     have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q85 rfl
     let q87 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 q76)
     have q88 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast m) 1 q59)) q87
     have q89 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q84 q86 q88
     have q90 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q79 (RankCircuits.Cash.Proof.certify _ _ _ _ q83 q80) q89
     have q92 := RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q10)
     have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q92 rfl
     have q94 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q76)
     have q95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q94 rfl
     have q96 := @RankCircuits.Cash.Proof.ajs ℝ q4 q87 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q70)
     have q97 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q95 q93 q96
     have q99 := @RankCircuits.Cash.Rules.castNatAdd ℝ q4 (2 * u) 2
     have q100 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q10) rfl
     have q101 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 2) q6 q100
     have q102 := Eq.trans (@RankCircuits.Cash.Rules.castNatMul ℝ q4 2 u) q101
     let q103 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q10
     have q104 := @RankCircuits.Cash.Proof.ajs ℝ q4 q103 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have q105 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q102 (@RankCircuits.Cash.Proof.normNat ℝ q4 2) q104
     have q106 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q76 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q107 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q99 q105) (RankCircuits.Cash.Proof.normNeg _ _ _ q57 q106) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q108 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge m (2 * u + 2) hm
     have q109 := RankCircuits.Cash.Proof.certify _ _ _ _ q107 q108
     have q111 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q10 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q112 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q10) q52 q103 RankCircuits.Cash.Proof.z q52 q111 (@RankCircuits.Cash.Proof.azl ℝ q4 q52)
     have q113 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q52
     let q114 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q52
     have q115 := @RankCircuits.Cash.Proof.right1 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q103 q53 q52 q114 q112 q113
     have q116 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q117 := @RankCircuits.Cash.Proof.left0 ℝ _ q45 q47 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q44) RankCircuits.Cash.Proof.z q47 q116 (@RankCircuits.Cash.Proof.azl ℝ q4 q47)
     have q118 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q115 q117 (@RankCircuits.Cash.Proof.aj ℝ q4 q114 q47)
     have q120 := Grains.Proof.step _ _ _ q34 (@Grains.Proof.head q3 _ 1000000 _ (@Grains.Proof.tail _ q3 64 _ q18)) 1 1 _ 0 _ _ (Grains.Proof.nil (Nat.cast (Scale.T P.s))) rfl
     have q121 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q16 q17) (Grains.Proof.head _ _ _ _ q18) 0 1 _ 1 q8 q8 q120 rfl
     have q122 := Grains.Proof.step _ _ _ q16 q17 0 0 _ 64 q8 q46 q121 rfl
     have q123 := Grains.Proof.step _ _ _ q15 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2048 q8 q46 q122 rfl
     have q124 := Grains.Proof.step _ _ _ q14 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65536 q8 q46 q123 rfl
     have q125 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q13 0 0 _ 65536 q8 q46 q124 rfl
     let q126 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q46
     have q127 := Grains.Proof.repay 1000000 65536 13 q8 q46 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q8) q126)
       (Grains.Proof.b_one 1000000 rfl) q125 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q128 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q8) rfl
     have q129 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q46) rfl
     let q130 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q8
     have q131 := @RankCircuits.Cash.Proof.aj ℝ q4 q130 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q46)
     have q132 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q128 q129 q131
     have q133 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q127 q27 q132
     have q134 := Grains.Proof.step _ _ _ q34 (@Grains.Proof.head q3 _ 1000000 _ (@Grains.Proof.tail _ q3 64 _ q18)) 0 1 _ 1 _ _ (Grains.Proof.nil (Nat.cast (Scale.T P.s))) rfl
     have q135 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q16 q17) (Grains.Proof.head _ _ _ _ q18) 0 1 _ 1000001 RankCircuits.Cash.Proof.eps q8 q134 rfl
     have q136 := Grains.Proof.step _ _ _ q16 q17 0 0 _ 64000064 RankCircuits.Cash.Proof.eps q46 q135 rfl
     have q137 := Grains.Proof.step _ _ _ q15 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2048002048 RankCircuits.Cash.Proof.eps q46 q136 rfl
     have q138 := Grains.Proof.step _ _ _ q14 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65536065536 RankCircuits.Cash.Proof.eps q46 q137 rfl
     have q139 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q13 0 0 _ 65536065536 RankCircuits.Cash.Proof.eps q46 q138 rfl
     have q140 := Grains.Proof.repay 1000000 65536065536 13 RankCircuits.Cash.Proof.eps q46 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
       ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q126) (Grains.Proof.b_one 1000000 rfl) q139 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ q126)
     have q141 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q140 q27 (@RankCircuits.Cash.Proof.mulL ℝ _ _ q126 _ _ _ _ q29 q129 (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q142 := @RankCircuits.Cash.Proof.ajs ℝ q4 q130 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps)
     have q143 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q46 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨1, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
     have q144 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q130) (RankCircuits.Cash.Proof.leaf
       ⟨1, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q46)
     have q145 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q142 q143 q144
     have q146 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q133 q141 q145
     have q147 := Grains.Proof.lower _ _ _ q34 (@Grains.Proof.head q3 _ 1000000 _ (@Grains.Proof.tail _ q3 64 _ q18))
     have q148 := Grains.Proof.pre_pos _ 1 _ q147 Grains.Proof.eps_pos
     have q149 := Grains.Proof.pos (⟨249999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _
       (Grains.Proof.pre_pos _ 1 _ q34 q148) rfl
     have q150 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q146 q149 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ q126 _ (@RankCircuits.Cash.Proof.aLeaf ℝ _ q46 _ _ _ rfl) (@RankCircuits.Cash.Proof.aj ℝ _ _ q126))
     have q152 := fun (q1 : ¬Nat.cast (m * q2) ≤ Nat.cast u * q3 ^ 2) => have q73 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q72 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
       have q91 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q73 q90 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q87 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q87) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
       (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q98 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q35 rfl) q91 q97 :); have q110 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q98 q109
       (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ q106 (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
       have q119 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q56 q110 q118 :);
       have q151 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q119 q150 (@RankCircuits.Cash.Proof.both ℝ _ q114 q47 _ q126 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ q52 _ q130 _ _ _
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q8 _ _ rfl) q74) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q46 _ _ rfl) q74) :); (RankCircuits.Cash.Proof.hfalse q151 :)
     exact Classical.byContradiction q152)

  obtain ⟨w,s,good,prod⟩ := W.produce x.good (μ.portfolio f.input) b (2*u)
    (by (set_option backward.isDefEq.respectTransparency false in
         let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
         have q3 := @RankCircuits.Cash.Proof.sendCmp ℝ q2 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Scale.T P.s) u big
         have q4 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast u)
         have q5 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (Scale.T P.s))
         let q6 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (Scale.T P.s)) 1 RankCircuits.Cash.Proof.eps
         have q7 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         let q8 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps
         have q9 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
         have q10 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q4 (RankCircuits.Cash.Proof.normNeg _ _ _ q5 q7) q9
         have q11 := Grains.Proof.pos (⟨2, 0, 0⟩) _ Grains.Proof.eps_pos rfl
         have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q8) rfl
         have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q6) rfl
         have q14 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q12 q13 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
         have q15 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q10 q3) q11 q14
         have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q2 q8) rfl
         have q17 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 2) q4 q16
         have q18 := Eq.trans (@RankCircuits.Cash.Rules.castNatMul ℝ q2 2 u) q17
         have q19 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q8) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
         have q20 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q18 (@RankCircuits.Cash.Proof.normOne ℝ q2) q19
         have q21 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q22 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q8 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
         have q23 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
         have q24 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q21 q22 q23
         have q25 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast (2 * u)) RankCircuits.Cash.Proof.eps) _ _ q20 q24
         have q26 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q27 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q8)
         have q28 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 2) q25 (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q26 q27)
         have q31 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
         have q32 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q31
         have q33 := Grains.Proof.lower _ _ _ q32 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
         have q34 := Grains.Proof.lower _ _ _ q33 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
         have q35 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
         have q36 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
         have q37 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q34 q35) (Grains.Proof.head _ _ _ _ q36)
         have q38 := Grains.Proof.step _ _ _ q37 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q36)) 0 1 _ 1 _ _ (Grains.Proof.nil (Nat.cast (Scale.T P.s))) rfl
         have q39 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q34 q35) (Grains.Proof.head _ _ _ _ q36) 0 0 _ 1000000 RankCircuits.Cash.Proof.eps q6 q38 rfl
         have q40 := Grains.Proof.step _ _ _ q34 q35 0 0 _ 64000000 RankCircuits.Cash.Proof.eps q6 q39 rfl
         have q41 := Grains.Proof.step _ _ _ q33 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2048000000 RankCircuits.Cash.Proof.eps q6 q40 rfl
         have q42 := Grains.Proof.step _ _ _ q32 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65536000000 RankCircuits.Cash.Proof.eps q6 q41 rfl
         have q43 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 65536000000 RankCircuits.Cash.Proof.eps q6 q42 rfl
         have q44 := Grains.Proof.repay 1000000 65536000000 13 RankCircuits.Cash.Proof.eps q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
           ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6)) (Grains.Proof.b_one 1000000 rfl) q43 rfl
           (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
         have q45 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
         have q46 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
         have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
           (⟨0, 1, 0⟩) q46 rfl
         have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
           (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q6) rfl
         have q49 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
           ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q6)
         have q50 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q47 q48 q49
         have q51 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q44 q45 q50
         have q52 := Grains.Proof.lower _ _ _ q37 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q36))
         have q53 := Grains.Proof.pre_pos _ 1 _ q52 Grains.Proof.eps_pos
         have q54 := Grains.Proof.pos (⟨1999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q53 rfl
         have q55 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q6 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
           (⟨1999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨2, 0, 0⟩) rfl
         have q56 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q6)
         have q57 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q51 q54 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q55 q56)
         have q59 := fun (q1 : ¬2 ≤ 2 * u) => have q29 := (@RankCircuits.Cash.Proof.sendGap ℝ q2 ℕ (RankCircuits.Cash.embeddingNat ℝ) (2 * u) 2 rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
           have q30 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q15 (RankCircuits.Cash.Proof.certify _ _ _ _ q28 q29) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
           (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ q22 (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
           have q58 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q30 q57 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q21 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q6 _ _ rfl) q23) :);
           (RankCircuits.Cash.Proof.hfalse q58 :)
         exact Classical.byContradiction q59)) h.vol (r.fork h).hero
    ((rich _).has (by (set_option backward.isDefEq.respectTransparency false in
                       let q2 : ℝ := Nat.cast (SlotList.size (Block.slots (Block.copies A (2 * u + 2))))
                       let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                       have q4 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast u)
                       have q5 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                       have q6 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q5
                       let q7 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps
                       have q8 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7)
                       have q9 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q4 q6 q8
                       have q10 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q9 (@RankCircuits.Cash.Rules.natNonneg ℝ q3 u)
                       have q11 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                       have q12 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q11
                       have q13 := Grains.Proof.lower _ _ _ q12 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                       have q14 := Grains.Proof.lower _ _ _ q13 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                       have q15 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                       have q16 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                       have q17 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q14 q15) (Grains.Proof.head _ _ _ _ q16)
                       let q18 : ℝ := Nat.cast (Scale.T P.s)
                       have q19 := Grains.Proof.step _ _ _ q17 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q16)) 0 1 _ 1 _ _ (Grains.Proof.nil q18) rfl
                       let q20 := RankCircuits.Cash.Proof.pre q18 1 RankCircuits.Cash.Proof.eps
                       have q21 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q14 q15) (Grains.Proof.head _ _ _ _ q16) 2 0 _ 999998 RankCircuits.Cash.Proof.eps q20 q19 rfl
                       let q22 : ℝ := Nat.cast P.s.M
                       let q23 := RankCircuits.Cash.Proof.pre q22 2 RankCircuits.Cash.Proof.eps
                       have q24 := Grains.Proof.step _ _ _ q14 q15 0 0 _ 63999872 q23 q20 q21 rfl
                       have q25 := Grains.Proof.step _ _ _ q13 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2047995904 q23 q20 q24 rfl
                       have q26 := Grains.Proof.step _ _ _ q12 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65535868928 q23 q20 q25 rfl
                       have q27 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 65535868928 q23 q20 q26 rfl
                       let q28 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q20
                       have q29 := Grains.Proof.repay 1000000 65535868928 13 q23 q20 (RankCircuits.Cash.Proof.node q28 (RankCircuits.Cash.Proof.leaf
                         ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q23)) (Grains.Proof.b_one 1000000 rfl) q27 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                       have q30 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                       have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                         (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q20) rfl
                       have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                         (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q23) rfl
                       let q33 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q23
                       have q34 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q20) q33
                       have q35 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q31 q32 q34
                       have q36 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q29 q30 q35
                       have q37 := Grains.Proof.lower _ _ _ q17 (@Grains.Proof.head q22 q18 1000000 _ (@Grains.Proof.tail _ q22 64 _ q16))
                       have q38 := Grains.Proof.pre_pos _ 1 _ q37 Grains.Proof.eps_pos
                       have q39 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q38 rfl
                       have q40 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q20 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                         (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                       have q41 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q40 (@RankCircuits.Cash.Proof.aj ℝ q3 q28 q33)
                       have q42 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q36 q39 q41
                       have q43 := RankCircuits.Cash.Proof.preR q18 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q7)
                       have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 rfl
                       have q45 := RankCircuits.Cash.Proof.preR q22 _ _ _ 2 (@RankCircuits.Cash.Proof.epsR ℝ q3 q7)
                       have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q45 rfl
                       let q47 := RankCircuits.Cash.Proof.pre q18 1 q7
                       let q48 := RankCircuits.Cash.Proof.pre q22 2 q7
                       have q49 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q47) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q48)
                       have q50 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q44 q46 q49
                       have q51 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q10 q42 q50
                       have q52 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q53 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q4 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q18) q44
                       have q54 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q47)
                       have q55 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 d) (RankCircuits.Cash.Proof.normNeg _ _ _ q53 q52) q54
                       have q56 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q55 le
                       have q57 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q58 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 d) q57
                       let q59 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                       let q60 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q59
                       have q61 := @RankCircuits.Cash.Proof.ajs ℝ q3 q60 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps))
                       have q62 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q58 q61
                       have q65 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                       have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q22 _ _ _ 1 1 q65) rfl
                       have q67 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q22 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q22)) q66
                       have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 rfl
                       let q69 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q48
                       have q70 := @RankCircuits.Cash.Proof.normMul ℝ _ (Nat.cast u) (q22 ^ 2) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q23) q69 q4 q67 q68
                       have q71 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       let q72 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q59
                       have q73 := @RankCircuits.Cash.Proof.normNeg ℝ _ q2 q60 q72 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q71
                       have q74 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q70 q73 (@RankCircuits.Cash.Proof.aj ℝ q3 q69 q72)
                       have q75 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q74 (size _ (@le_rfl ℕ Nat.instPreorder (2 * u + 2)))
                       have q78 := fun (q1 : ¬q2 ≤ d) => have q63 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q62 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                         have q64 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q56 q63 (@RankCircuits.Cash.Proof.right0 ℝ _ _ q60 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q57 (@RankCircuits.Cash.Proof.azr ℝ _ _))
                         (@RankCircuits.Cash.Proof.aj ℝ _ _ q60)) :); have q76 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q64 q75 (@RankCircuits.Cash.Proof.both ℝ _ _ q60 q69 q72 _ _ _
                         (@RankCircuits.Cash.Proof.aj ℝ _ _ q69) q71 (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q77 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q51 q76
                         (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q69 _ _ _ q52 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q48 _ _ rfl) q5) :); (RankCircuits.Cash.Proof.hfalse q77 :)
                       exact Classical.byContradiction q78)))
  have bound := size (2*u) (by omega)
  have mv : x.w.Move (A.copies (2*u)).slots w := prod.move
  obtain ⟨y,rfl,walk⟩ := sf.walk good mv
    ((rich _).combine x.has x.owned.special (by (set_option backward.isDefEq.respectTransparency false in
                                                 let q2 : ℝ := Nat.cast (SlotList.size (Block.slots (Block.copies A (2 * u))))
                                                 let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                 have q4 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast u)
                                                 have q5 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                                                 have q6 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q5
                                                 let q7 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps
                                                 have q8 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7)
                                                 have q9 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q4 q6 q8
                                                 have q10 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q9 (@RankCircuits.Cash.Rules.natNonneg ℝ q3 u)
                                                 have q11 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                 have q12 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q11
                                                 have q13 := Grains.Proof.lower _ _ _ q12 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                 have q14 := Grains.Proof.lower _ _ _ q13 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                 have q15 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                 have q16 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                 have q17 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q14 q15) (Grains.Proof.head _ _ _ _ q16)
                                                 let q18 : ℝ := Nat.cast (Scale.T P.s)
                                                 have q19 := Grains.Proof.step _ _ _ q17 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q16)) 0 1 _ 1 _ _ (Grains.Proof.nil q18) rfl
                                                 let q20 := RankCircuits.Cash.Proof.pre q18 1 RankCircuits.Cash.Proof.eps
                                                 have q21 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q14 q15) (Grains.Proof.head _ _ _ _ q16) 2 0 _ 999998 RankCircuits.Cash.Proof.eps q20 q19 rfl
                                                 let q22 : ℝ := Nat.cast P.s.M
                                                 let q23 := RankCircuits.Cash.Proof.pre q22 2 RankCircuits.Cash.Proof.eps
                                                 have q24 := Grains.Proof.step _ _ _ q14 q15 0 0 _ 63999872 q23 q20 q21 rfl
                                                 have q25 := Grains.Proof.step _ _ _ q13 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                   (Scale.grain P.s))))) 0 0 _ 2047995904 q23 q20 q24 rfl
                                                 have q26 := Grains.Proof.step _ _ _ q12 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65535868928 q23 q20 q25 rfl
                                                 have q27 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 65535868928 q23 q20 q26 rfl
                                                 let q28 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q20
                                                 have q29 := Grains.Proof.repay 1000000 65535868928 13 q23 q20 (RankCircuits.Cash.Proof.node q28 (RankCircuits.Cash.Proof.leaf
                                                   ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q23)) (Grains.Proof.b_one 1000000 rfl) q27 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                 have q30 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                 have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                   (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q20) rfl
                                                 have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                   (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q23) rfl
                                                 let q33 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q23
                                                 have q34 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q20) q33
                                                 have q35 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q31 q32 q34
                                                 have q36 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q29 q30 q35
                                                 have q37 := Grains.Proof.lower _ _ _ q17 (@Grains.Proof.head q22 q18 1000000 _ (@Grains.Proof.tail _ q22 64 _ q16))
                                                 have q38 := Grains.Proof.pre_pos _ 1 _ q37 Grains.Proof.eps_pos
                                                 have q39 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q38 rfl
                                                 have q40 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q20 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                   (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                                 have q41 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q40 (@RankCircuits.Cash.Proof.aj ℝ q3 q28 q33)
                                                 have q42 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q36 q39 q41
                                                 have q43 := RankCircuits.Cash.Proof.preR q18 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q7)
                                                 have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 rfl
                                                 have q45 := RankCircuits.Cash.Proof.preR q22 _ _ _ 2 (@RankCircuits.Cash.Proof.epsR ℝ q3 q7)
                                                 have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q45 rfl
                                                 let q47 := RankCircuits.Cash.Proof.pre q18 1 q7
                                                 let q48 := RankCircuits.Cash.Proof.pre q22 2 q7
                                                 have q49 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q47) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q48)
                                                 have q50 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q44 q46 q49
                                                 have q51 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q10 q42 q50
                                                 have q52 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q53 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q4 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q18) q44
                                                 have q54 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf
                                                   ⟨0, 1, 0⟩ q47)
                                                 have q55 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 d) (RankCircuits.Cash.Proof.normNeg _ _ _ q53 q52) q54
                                                 have q56 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q55 le
                                                 have q57 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q58 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 d) q57
                                                 let q59 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                                                 let q60 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q59
                                                 have q61 := @RankCircuits.Cash.Proof.ajs ℝ q3 q60 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps))
                                                 have q62 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q58 q61
                                                 have q65 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                                                 have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q22 _ _ _ 1 1 q65) rfl
                                                 have q67 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q22 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q22)) q66
                                                 have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 rfl
                                                 let q69 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q48
                                                 have q70 := @RankCircuits.Cash.Proof.normMul ℝ _ (Nat.cast u) (q22 ^ 2) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q23) q69 q4 q67 q68
                                                 have q71 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 let q72 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q59
                                                 have q73 := @RankCircuits.Cash.Proof.normNeg ℝ _ q2 q60 q72 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q71
                                                 have q74 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q70 q73 (@RankCircuits.Cash.Proof.aj ℝ q3 q69 q72)
                                                 have q75 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q74 bound
                                                 have q78 := fun (q1 : ¬q2 ≤ d) => have q63 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q62 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                                   have q64 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q56 q63 (@RankCircuits.Cash.Proof.right0 ℝ _ _ q60 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q57
                                                   (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q60)) :); have q76 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q64 q75
                                                   (@RankCircuits.Cash.Proof.both ℝ _ _ q60 q69 q72 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q69) q71 (@RankCircuits.Cash.Proof.azr ℝ _ _)) :);
                                                   have q77 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q51 q76 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q69 _ _ _ q52
                                                   (@RankCircuits.Cash.Proof.cLeaf ℝ _ q48 _ _ rfl) q5) :); (RankCircuits.Cash.Proof.hfalse q77 :)
                                                 exact Classical.byContradiction q78))).swap
    (by (set_option backward.isDefEq.respectTransparency false in
         let q2 : ℝ := Nat.cast (SlotList.size (Block.slots (Block.copies A (2 * u))))
         let q3 := Scale.H P.s
         have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
         have q5 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
         have q6 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q5
         have q7 := Grains.Proof.lower _ _ _ q6 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
         have q8 := Grains.Proof.lower _ _ _ q7 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
         have q9 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
         have q10 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
         have q11 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q8 q9) (Grains.Proof.head _ _ _ _ q10)
         have q12 := Grains.Proof.lower _ _ _ q11 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q10))
         have q13 := Grains.Proof.lower _ _ _ q12 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q10)))
         have q14 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q10)))
         have q15 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q10)))
         have q16 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q13 q14) (Grains.Proof.head _ _ _ _ q15)
         have q17 := Grains.Proof.pre_pos _ 1 _ q16 Grains.Proof.eps_pos
         let q18 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
         have q19 := @RankCircuits.Cash.Proof.epsL ℝ q18 RankCircuits.Cash.Proof.eps
         have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q19 rfl
         have q21 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q18 2) q20
         let q22 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
         have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q18 q22) rfl
         have q24 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q18 q3) q21 q23
         have q25 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q18 q3 2) q24
         have q26 := @RankCircuits.Cash.Proof.cLeaf ℝ q18 q22 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
         let q27 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
         let q28 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q27
         have q29 := @RankCircuits.Cash.Proof.aj ℝ q18 q28 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q22)
         have q30 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q18 q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q25 q26) q29
         have q32 := @RankCircuits.Cash.Proof.normAtom ℝ q18 (Nat.cast u)
         let q33 : ℝ := Nat.cast P.s.M
         have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q33 _ _ _ 1 1 q19) rfl
         have q35 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q34
         let q36 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps
         have q37 := RankCircuits.Cash.Proof.preR q33 _ _ _ 2 (@RankCircuits.Cash.Proof.epsR ℝ q18 q36)
         have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
         have q39 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q32 q35 q38
         have q40 := @RankCircuits.Cash.Proof.cLeaf ℝ q18 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         let q41 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q27
         have q42 := @RankCircuits.Cash.Proof.normNeg ℝ _ q2 q28 q41 (@RankCircuits.Cash.Proof.normAtom ℝ q18 q2) q40
         have q43 := @RankCircuits.Cash.Proof.ajs ℝ q18 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q33 2 q36)) q41
         have q44 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q39 q42 q43
         have q45 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q44 bound
         have q47 := Grains.Proof.pre_pos _ 1 _ q12 Grains.Proof.eps_pos
         let q48 : ℝ := Nat.cast (Scale.T P.s)
         have q49 := RankCircuits.Cash.Proof.preR q48 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q18 q22)
         have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q49 rfl
         have q51 := RankCircuits.Cash.Proof.preR q48 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q18 q36)
         have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q33 _ _ _ 2 q51) (@Eq.refl Bool true)
         let q53 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ (RankCircuits.Cash.Proof.pre q48 1 q22)
         let q54 := RankCircuits.Cash.Proof.pre q48 1 q36
         let q55 := RankCircuits.Cash.Proof.pre q33 2 q54
         have q56 := @RankCircuits.Cash.Proof.ajs ℝ q18 q53 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q55)
         have q57 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q50 q52 q56
         have q59 := @RankCircuits.Cash.Proof.cLeaf ℝ q18 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 rfl
         let q61 := RankCircuits.Cash.Proof.pre q48 1 RankCircuits.Cash.Proof.eps
         let q62 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q61
         have q63 := @RankCircuits.Cash.Proof.normMul ℝ _ (Nat.cast u) q48 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q36) q62 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q54) q32 (@RankCircuits.Cash.Proof.normAtom ℝ q18 q48) q60
         have q64 := @RankCircuits.Cash.Proof.aj ℝ q18 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q22) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q54)
         have q65 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q18 q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q63 q59) q64
         have q66 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q65 low
         have q67 := Grains.Proof.pre_pos _ 2 _ q11 Grains.Proof.eps_pos
         have q68 := @RankCircuits.Cash.Proof.preR ℝ _ q33 q54 RankCircuits.Cash.Proof.eps q54 2 (@RankCircuits.Cash.Proof.epsR ℝ q18 q54)
         have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q68 (@Eq.refl Bool true)
         have q70 := RankCircuits.Cash.Proof.preR q33 _ _ _ 2 (@RankCircuits.Cash.Proof.epsR ℝ q18 q22)
         have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q70 rfl
         let q72 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q33 2 q22)
         have q73 := @RankCircuits.Cash.Proof.ajs ℝ q18 q72 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q55)
         have q74 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q71 q69 q73
         have q75 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q66 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q67 rfl) q74
         have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q49 rfl
         have q78 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q77 q71 (@RankCircuits.Cash.Proof.ajs ℝ q18 q53 q72)
         have q80 := Grains.Proof.step _ _ _ q11 (@Grains.Proof.head q33 q48 1000000 _ (@Grains.Proof.tail _ q33 64 _ q10)) 0 1 _ 1 _ _ (Grains.Proof.nil q48) rfl
         have q81 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q8 q9) (Grains.Proof.head _ _ _ _ q10) 2 0 _ 999998 RankCircuits.Cash.Proof.eps q61 q80 rfl
         let q82 := RankCircuits.Cash.Proof.pre q33 2 RankCircuits.Cash.Proof.eps
         have q83 := Grains.Proof.step _ _ _ q8 q9 0 0 _ 63999872 q82 q61 q81 rfl
         have q84 := Grains.Proof.step _ _ _ q7 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2047995904 q82 q61 q83 rfl
         have q85 := Grains.Proof.step _ _ _ q6 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65535868928 q82 q61 q84 rfl
         have q86 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q5 0 0 _ 65535868928 q82 q61 q85 rfl
         have q87 := Grains.Proof.repay 1000000 65535868928 13 q82 q61 (RankCircuits.Cash.Proof.node q62 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q82))
           (Grains.Proof.b_one 1000000 rfl) q86 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ q62)
         have q88 := @RankCircuits.Cash.Proof.hpos ℝ q18 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
         have q89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
           (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q18 q61) rfl
         have q90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
           (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q18 q82) rfl
         let q91 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q82
         have q92 := @RankCircuits.Cash.Proof.aj ℝ q18 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q61) q91
         have q93 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q89 q90 q92
         have q94 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q87 q88 q93
         have q95 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q47 rfl
         have q96 := @RankCircuits.Cash.Proof.aLeaf ℝ q18 q61 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
           (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 1⟩) rfl
         have q97 := @RankCircuits.Cash.Proof.aj ℝ q18 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q61) q91
         have q98 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q94 q95 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q96 q97)
         have q100 := fun (q1 : ¬q2 ≤ q3 / 2) => have q31 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q30 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q46 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q31 q45
           (@RankCircuits.Cash.Proof.both ℝ _ q28 _ q41 _ _ _ _ q40 (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); have q58 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q46
           (Grains.Proof.pos (⟨1, 0, 0⟩) _ q47 rfl) q57 :); have q76 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q58 q75 (@RankCircuits.Cash.Proof.both ℝ _ _ q53 _ q72 _ _ _
           (@RankCircuits.Cash.Proof.cLeaf ℝ _ q55 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.ajs ℝ _ q53 q72) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); have q79 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _
           (Grains.Proof.pos (⟨1, 0, 0⟩) _ q17 rfl) q76 q78 :); have q99 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q79 q98 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q91 _ _ _
           (@RankCircuits.Cash.Proof.cLeaf ℝ _ q61 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q82 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q99 :)
         exact Classical.byContradiction q100))
  have p : x.w.Preserves (2*u) y.w (2*u) :=
    mv.preserves_rich walk.has.left (rich _) (by (set_option backward.isDefEq.respectTransparency false in
                                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                  let q3 : ℝ := Nat.cast (SlotList.size (Block.slots (Block.copies A (2 * u))))
                                                  let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                  have q5 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast u)
                                                  have q6 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                                                  have q7 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q6
                                                  let q8 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps
                                                  have q9 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8)
                                                  have q10 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q5 q7 q9
                                                  have q11 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q10 (@RankCircuits.Cash.Rules.natNonneg ℝ q4 u)
                                                  have q12 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                  have q13 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q12
                                                  have q14 := Grains.Proof.lower _ _ _ q13 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                  have q15 := Grains.Proof.lower _ _ _ q14 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                  have q16 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                  have q17 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                  have q18 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q15 q16) (Grains.Proof.head _ _ _ _ q17)
                                                  let q19 : ℝ := Nat.cast (Scale.T P.s)
                                                  have q20 := Grains.Proof.step _ _ _ q18 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q17)) 0 1 _ 1 _ _ (Grains.Proof.nil q19) rfl
                                                  let q21 := RankCircuits.Cash.Proof.pre q19 1 RankCircuits.Cash.Proof.eps
                                                  have q22 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q15 q16) (Grains.Proof.head _ _ _ _ q17) 0 0 _ 1000000 RankCircuits.Cash.Proof.eps q21 q20 rfl
                                                  have q23 := Grains.Proof.step _ _ _ q15 q16 0 0 _ 64000000 RankCircuits.Cash.Proof.eps q21 q22 rfl
                                                  have q24 := Grains.Proof.step _ _ _ q14 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                    (Scale.grain P.s))))) 0 0 _ 2048000000 RankCircuits.Cash.Proof.eps q21 q23 rfl
                                                  have q25 := Grains.Proof.step _ _ _ q13 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                    (Scale.grain P.s)))) 0 0 _ 65536000000 RankCircuits.Cash.Proof.eps q21 q24 rfl
                                                  have q26 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _
                                                    (@Scale.grain _))) 0 0 _ 65536000000 RankCircuits.Cash.Proof.eps q21 q25 rfl
                                                  let q27 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q21
                                                  have q28 := Grains.Proof.repay 1000000 65536000000 13 RankCircuits.Cash.Proof.eps q21 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                    ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q27) (Grains.Proof.b_one 1000000 rfl) q26 rfl
                                                    (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                  have q29 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                  have q30 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                                  have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                    (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 2, 0⟩) q30 rfl
                                                  have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                    (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q21) rfl
                                                  have q33 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                    ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q21)
                                                  have q34 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q31 q32 q33
                                                  have q35 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q28 q29 q34
                                                  have q36 := Grains.Proof.lower _ _ _ q18 (@Grains.Proof.head _ q19 1000000 _ (@Grains.Proof.tail _ _ 64 _ q17))
                                                  have q37 := Grains.Proof.pre_pos _ 1 _ q36 Grains.Proof.eps_pos
                                                  have q38 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q37 rfl
                                                  have q39 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q35 q38 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ q27 _ (@RankCircuits.Cash.Proof.aLeaf ℝ _ q21 _ _ _ rfl)
                                                    (@RankCircuits.Cash.Proof.aj ℝ _ _ q27))
                                                  have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q8) rfl
                                                  have q41 := RankCircuits.Cash.Proof.preR q19 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q4 q8)
                                                  have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
                                                  let q43 := RankCircuits.Cash.Proof.pre q19 1 q8
                                                  have q44 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q8) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q43)
                                                  have q45 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q40 q42 q44
                                                  have q46 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q11 q39 q45
                                                  have q47 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q48 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q5 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q19) q42
                                                  have q49 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf
                                                    ⟨0, 1, 0⟩ q43)
                                                  have q50 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 d) (RankCircuits.Cash.Proof.normNeg _ _ _ q48 q47) q49
                                                  have q51 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q50 le
                                                  have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q8) rfl
                                                  have q53 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 2) q5 q52
                                                  let q54 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
                                                  let q55 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q54
                                                  have q56 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q8) q55
                                                  have q57 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q53 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) q56
                                                  have q58 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q59 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 d) q58
                                                  have q60 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q57 q59 (@RankCircuits.Cash.Proof.left0 ℝ _ q55 _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q55 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                  have q64 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q15 q16) (Grains.Proof.head _ _ _ _ q17) 2 0 _ 999998 RankCircuits.Cash.Proof.eps q21 q20 rfl
                                                  let q65 : ℝ := Nat.cast P.s.M
                                                  let q66 := RankCircuits.Cash.Proof.pre q65 2 RankCircuits.Cash.Proof.eps
                                                  have q67 := Grains.Proof.step _ _ _ q15 q16 0 0 _ 63999872 q66 q21 q64 rfl
                                                  have q68 := Grains.Proof.step _ _ _ q14 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                    (Scale.grain P.s))))) 0 0 _ 2047995904 q66 q21 q67 rfl
                                                  have q69 := Grains.Proof.step _ _ _ q13 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65535868928 q66 q21 q68 rfl
                                                  have q70 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q12 0 0 _ 65535868928 q66 q21 q69 rfl
                                                  have q71 := Grains.Proof.repay 1000000 65535868928 13 q66 q21 (RankCircuits.Cash.Proof.node q27 (RankCircuits.Cash.Proof.leaf
                                                    ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q66)) (Grains.Proof.b_one 1000000 rfl) q70 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ q27)
                                                  have q72 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                  have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                    (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q21) rfl
                                                  have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                    (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q66) rfl
                                                  let q75 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q66
                                                  have q76 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q21) q75
                                                  have q77 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q73 q74 q76
                                                  have q78 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q71 q72 q77
                                                  have q79 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q21 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                    (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                  let q80 := RankCircuits.Cash.Proof.leaf ⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q21
                                                  have q81 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q79 (@RankCircuits.Cash.Proof.aj ℝ q4 q80 q75)
                                                  have q82 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q80 q75)
                                                  have q83 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q78 q35 (RankCircuits.Cash.Proof.right1 _ _ _ _ _ q81 q82)
                                                  have q84 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999997, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q37 rfl
                                                  have q85 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q21 (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                    (⟨999999999999999999999999999999999999999999999999999999999999999999999999999997, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                                  have q86 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q85 (@RankCircuits.Cash.Proof.aj ℝ q4 q27 q75)
                                                  have q87 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q27 q75)
                                                  have q88 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q83 q84 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q86 q87)
                                                  have q89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q54) rfl
                                                  have q90 := @RankCircuits.Cash.Proof.preR ℝ _ q19 q54 RankCircuits.Cash.Proof.eps q54 1 (@RankCircuits.Cash.Proof.epsR ℝ q4 q54)
                                                  have q91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q90 (@Eq.refl Bool true)
                                                  have q92 := RankCircuits.Cash.Proof.preR q65 _ _ _ 2 (@RankCircuits.Cash.Proof.epsR ℝ q4 q54)
                                                  have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q92 (@Eq.refl Bool true)
                                                  let q94 := RankCircuits.Cash.Proof.pre q19 1 q54
                                                  let q95 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q94
                                                  let q96 := RankCircuits.Cash.Proof.pre q65 2 q54
                                                  let q97 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q96
                                                  have q98 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q91 q93 (@RankCircuits.Cash.Proof.aj ℝ q4 q95 q97)
                                                  have q99 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q54) (RankCircuits.Cash.Proof.node q95 q97)
                                                  have q100 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q89 q98 q99
                                                  have q102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q65 _ _ _ 1 1 q30) rfl
                                                  have q103 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q65 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q65)) q102
                                                  have q104 := RankCircuits.Cash.Proof.preR q65 _ _ _ 2 (@RankCircuits.Cash.Proof.epsR ℝ q4 q8)
                                                  have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q104 rfl
                                                  have q106 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q5 q103 q105
                                                  have q107 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  let q108 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q54
                                                  have q109 := @RankCircuits.Cash.Proof.normNeg ℝ _ q3 q55 q108 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) q107
                                                  let q110 := RankCircuits.Cash.Proof.pre q65 2 q8
                                                  have q111 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q110) q108
                                                  have q112 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q106 q109 q111
                                                  have q113 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q112 bound
                                                  have q114 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q54) rfl
                                                  have q115 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q90 rfl
                                                  let q116 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q54
                                                  let q117 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q94
                                                  have q118 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q114 q115 (@RankCircuits.Cash.Proof.ajs ℝ q4 q116 q117)
                                                  have q119 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q110) (@Eq.refl Bool true)
                                                  have q120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q65 _ _ _ 2 q41) (@Eq.refl Bool true)
                                                  let q121 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q110
                                                  let q122 := RankCircuits.Cash.Proof.pre q65 2 q43
                                                  let q123 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q122
                                                  have q124 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q119 q120 (@RankCircuits.Cash.Proof.ajs ℝ q4 q121 q123)
                                                  have q125 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q117 q116) (RankCircuits.Cash.Proof.node q123 q121)
                                                  have q126 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q118 q124 q125
                                                  have q127 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q113 q39 q126
                                                  have q128 := Grains.Proof.pre_pos _ 2 _ q18 Grains.Proof.eps_pos
                                                  have q129 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q92 rfl
                                                  have q130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q104 rfl
                                                  have q131 := @RankCircuits.Cash.Proof.preR ℝ _ q65 q43 RankCircuits.Cash.Proof.eps q43 2 (@RankCircuits.Cash.Proof.epsR ℝ q4 q43)
                                                  have q132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q131 (@Eq.refl Bool true)
                                                  let q133 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q110
                                                  let q134 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q122
                                                  have q135 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q130 q132 (@RankCircuits.Cash.Proof.ajs ℝ q4 q133 q134)
                                                  have q136 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q96) (RankCircuits.Cash.Proof.node q134 q133)
                                                  have q137 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q129 q135 q136
                                                  have q141 := fun (q1 : ¬2 * Nat.cast u + q3 ≤ d) => have q61 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q60 (@RankCircuits.Cash.Proof.negLE ℝ _ _ d q1) :);
                                                    have q62 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q51 q61 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ q55 _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ q55 _ _ q55 q58
                                                    (@RankCircuits.Cash.Proof.azl ℝ _ q55)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ q55 _)) :);
                                                    have q63 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q46 q62 (@RankCircuits.Cash.Proof.right1 ℝ _ q55 _ _ _ q55
                                                    (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q8 _ _ rfl) q47 q6) (@RankCircuits.Cash.Proof.azr ℝ _ q55)) :);
                                                    have q101 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q63 q88 q100 :);
                                                    have q138 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q62 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q128 rfl) q137 :);
                                                    have q139 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q127 q138 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                    (@RankCircuits.Cash.Proof.left0 ℝ _ q117 q116 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q117 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q116))
                                                    (@RankCircuits.Cash.Proof.both ℝ _ q123 q121 q134 q133 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q122 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q110 _ _
                                                    (@Eq.refl Bool true)) q6) (@RankCircuits.Cash.Proof.azr ℝ _ _)) :);
                                                    have q140 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q101 q139 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q116 _ _ _
                                                    (@RankCircuits.Cash.Proof.both ℝ _ q95 q97 q117 _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q94 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q96 _ _
                                                    (@Eq.refl Bool true)) q6) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q54 _ _ (@Eq.refl Bool true)) q6) :); (RankCircuits.Cash.Proof.hfalse q140 :)
                                                  exact Classical.byContradiction q141))
  refine ⟨y,walk.below (by (set_option backward.isDefEq.respectTransparency false in
                            let q2 : ℝ := Nat.cast (SlotList.size (Block.slots (Block.copies A (2 * u))))
                            let q3 : ℝ := Nat.cast P.s.M
                            let q4 : ℝ := Nat.cast (Scale.T P.s)
                            have q5 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                            have q6 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q5
                            have q7 := Grains.Proof.lower _ _ _ q6 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                            have q8 := Grains.Proof.lower _ _ _ q7 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                            have q9 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                            have q10 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                            have q11 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q8 q9) (Grains.Proof.head _ _ _ _ q10)
                            have q12 := Grains.Proof.pre_pos _ 5 _ q11 Grains.Proof.eps_pos
                            let q13 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                            have q14 := @RankCircuits.Cash.Proof.normAtom ℝ q13 (Nat.cast u)
                            have q15 := @RankCircuits.Cash.Proof.azl ℝ q13 RankCircuits.Cash.Proof.z
                            have q16 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q13) q15
                            let q17 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps
                            have q18 := @RankCircuits.Cash.Proof.azr ℝ q13 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q17)
                            have q19 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q14 q16 q18
                            have q20 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q19 (@RankCircuits.Cash.Rules.natNonneg ℝ q13 u)
                            have q21 := Grains.Proof.lower _ _ _ q11 (@Grains.Proof.head q3 q4 1000000 _ (@Grains.Proof.tail _ q3 64 _ q10))
                            have q22 := Grains.Proof.pre_pos _ 1 _ q21 Grains.Proof.eps_pos
                            have q23 := RankCircuits.Cash.Proof.preR q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q13 q17)
                            have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
                            have q25 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q20 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q22 rfl) q24
                            have q26 := @RankCircuits.Cash.Proof.epsL ℝ q13 RankCircuits.Cash.Proof.eps
                            have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q26) rfl
                            have q28 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)) q27
                            have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 2 q26) rfl
                            have q30 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q28 q29
                            have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 4 1 q26) rfl
                            have q32 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q30 (@RankCircuits.Cash.Proof.normAtom ℝ q13 q3) q31
                            let q33 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                            have q34 := RankCircuits.Cash.Proof.preR q3 _ _ _ 5 (@RankCircuits.Cash.Proof.epsR ℝ q13 q33)
                            have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 (@Eq.refl Bool true)
                            have q36 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q13 q2) q32 q35
                            have q37 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q14 (@RankCircuits.Cash.Proof.normAtom ℝ q13 q4) q24
                            let q38 := RankCircuits.Cash.Proof.pre q4 1 q17
                            have q39 := @RankCircuits.Cash.Proof.cLeaf ℝ q13 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q40 := @RankCircuits.Cash.Proof.aj ℝ q13 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 5 q33)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q38)
                            have q41 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q36 (RankCircuits.Cash.Proof.normNeg _ _ _ q37 q39) q40
                            have q44 := @RankCircuits.Cash.Proof.preL ℝ _ q3 RankCircuits.Cash.Proof.eps q33 q33 5 (@RankCircuits.Cash.Proof.epsL ℝ q13 q33)
                            have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q44 (@Eq.refl Bool true)
                            have q47 := Grains.Proof.step _ _ _ q11 (@Grains.Proof.head q3 q4 1000000 _ (@Grains.Proof.tail _ q3 64 _ q10)) 0 1 _ 1 _ _ (Grains.Proof.nil q4) rfl
                            let q48 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
                            have q49 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q8 q9) (Grains.Proof.head _ _ _ _ q10) 7 0 _ 999993 RankCircuits.Cash.Proof.eps q48 q47 rfl
                            let q50 := RankCircuits.Cash.Proof.pre q3 7 RankCircuits.Cash.Proof.eps
                            have q51 := Grains.Proof.step _ _ _ q8 q9 0 0 _ 63999552 q50 q48 q49 rfl
                            have q52 := Grains.Proof.step _ _ _ q7 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2047985664 q50 q48 q51 rfl
                            have q53 := Grains.Proof.step _ _ _ q6 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65535541248 q50 q48 q52 rfl
                            have q54 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q5 0 0 _ 65535541248 q50 q48 q53 rfl
                            let q55 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q48
                            have q56 := Grains.Proof.repay 1000000 65535541248 13 q50 q48 (RankCircuits.Cash.Proof.node q55 (RankCircuits.Cash.Proof.leaf
                              ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q50)) (Grains.Proof.b_one 1000000 rfl) q54 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                            have q57 := @RankCircuits.Cash.Proof.hpos ℝ q13 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                            have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                              (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q13 q48) rfl
                            have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                              (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q13 q50) rfl
                            let q60 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q50
                            have q61 := @RankCircuits.Cash.Proof.aj ℝ q13 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q48) q60
                            have q62 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q58 q59 q61
                            have q63 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q56 q57 q62
                            have q64 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q22 rfl
                            have q65 := @RankCircuits.Cash.Proof.aLeaf ℝ q13 q48 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                              (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                            have q66 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q65 (@RankCircuits.Cash.Proof.aj ℝ q13 q55 q60)
                            have q67 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q63 q64 q66
                            have q68 := RankCircuits.Cash.Proof.preR q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q13 q33)
                            have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q68 rfl
                            have q70 := RankCircuits.Cash.Proof.preR q3 _ _ _ 7 (@RankCircuits.Cash.Proof.epsR ℝ q13 q33)
                            have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q70 rfl
                            let q72 := RankCircuits.Cash.Proof.pre q4 1 q33
                            let q73 := RankCircuits.Cash.Proof.pre q3 7 q33
                            have q74 := @RankCircuits.Cash.Proof.ajs ℝ q13 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q72) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q73)
                            have q75 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q69 q71 q74
                            have q77 := RankCircuits.Cash.Proof.preR q3 _ _ _ 2 (@RankCircuits.Cash.Proof.epsR ℝ q13 q17)
                            have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q77 rfl
                            have q79 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q14 q28 q78
                            have q80 := @RankCircuits.Cash.Proof.cLeaf ℝ q13 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q81 := @RankCircuits.Cash.Proof.normNeg ℝ _ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q33) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q33) (@RankCircuits.Cash.Proof.normAtom ℝ q13 q2) q80
                            have q82 := @RankCircuits.Cash.Proof.aj ℝ q13 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 2 q17)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q33)
                            have q83 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q79 q81 q82
                            have q84 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q83 bound
                            have q85 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q68 rfl
                            have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q3 _ _ _ 2 q23) rfl
                            let q87 := RankCircuits.Cash.Proof.pre q3 2 q38
                            have q88 := @RankCircuits.Cash.Proof.aj ℝ q13 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q87) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q72)
                            have q89 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q86 q85 q88
                            have q90 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q84 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q22 rfl) q89
                            have q91 := Grains.Proof.pre_pos _ 2 _ q11 Grains.Proof.eps_pos
                            have q92 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q38 RankCircuits.Cash.Proof.eps q38 2 (@RankCircuits.Cash.Proof.epsR ℝ q13 q38)
                            have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q92 (@Eq.refl Bool true)
                            have q94 := RankCircuits.Cash.Proof.preB q3 _ _ _ 5 2 (@RankCircuits.Cash.Proof.epsR ℝ q13 q33)
                            have q95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q94 rfl
                            have q96 := @RankCircuits.Cash.Proof.ajs ℝ q13 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q73) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q87)
                            have q97 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q95 q93 q96
                            have q101 := fun (q1 : ¬q2 * q3 ^ 5 ≤ Nat.cast u * q4) => have q42 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q41 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                              have q43 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q25 q42 (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ q39 (@RankCircuits.Cash.Proof.azr ℝ _ _)) :);
                              have q46 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q12 rfl) q43 q45 :);
                              have q76 := (RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q46 q67 q75 :); have q98 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q42 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q91 rfl) q97 :);
                              have q99 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q90 q98 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                              (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q87 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                              have q100 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q76 q99 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                              (@RankCircuits.Cash.Proof.cLeaf ℝ _ q73 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q72 _ _ (@Eq.refl Bool true)) q15) :); (RankCircuits.Cash.Proof.hfalse q100 :)
                            exact Classical.byContradiction q101)),p,s,?_⟩
  intro z p' delta
  refine prod.certify h.good e ?_ ?_ (Nat.cast_le.mpr big) delta
  · push_cast
    exact p.rich ((r.fork h).mono (by (set_option backward.isDefEq.respectTransparency false in
                                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                       let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                       have q4 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast u)
                                       have q5 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                                       have q6 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q5
                                       let q7 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps
                                       have q8 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7)
                                       have q9 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q4 q6 q8
                                       have q10 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q9 (@RankCircuits.Cash.Rules.natNonneg ℝ q3 u)
                                       have q11 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                       have q12 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q11
                                       have q13 := Grains.Proof.lower _ _ _ q12 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                       have q14 := Grains.Proof.lower _ _ _ q13 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                       have q15 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                       have q16 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                       have q17 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q14 q15) (Grains.Proof.head _ _ _ _ q16)
                                       let q18 : ℝ := Nat.cast (Scale.T P.s)
                                       have q19 := Grains.Proof.step _ _ _ q17 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q16)) 0 1 _ 1 _ _ (Grains.Proof.nil q18) rfl
                                       let q20 := RankCircuits.Cash.Proof.pre q18 1 RankCircuits.Cash.Proof.eps
                                       have q21 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q14 q15) (Grains.Proof.head _ _ _ _ q16) 0 0 _ 1000000 RankCircuits.Cash.Proof.eps q20 q19 rfl
                                       have q22 := Grains.Proof.step _ _ _ q14 q15 0 0 _ 64000000 RankCircuits.Cash.Proof.eps q20 q21 rfl
                                       have q23 := Grains.Proof.step _ _ _ q13 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                         (Scale.grain P.s))))) 0 0 _ 2048000000 RankCircuits.Cash.Proof.eps q20 q22 rfl
                                       have q24 := Grains.Proof.step _ _ _ q12 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65536000000 RankCircuits.Cash.Proof.eps q20 q23 rfl
                                       have q25 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _
                                         (@Scale.grain _))) 0 0 _ 65536000000 RankCircuits.Cash.Proof.eps q20 q24 rfl
                                       let q26 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q20
                                       have q27 := Grains.Proof.repay 1000000 65536000000 13 RankCircuits.Cash.Proof.eps q20 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                         ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q26) (Grains.Proof.b_one 1000000 rfl) q25 rfl
                                         (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q28 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                       have q29 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                                       have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                         (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 2, 0⟩) q29 rfl
                                       have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                         (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q20) rfl
                                       have q32 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                         ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q20)
                                       have q33 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q30 q31 q32
                                       have q34 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q27 q28 q33
                                       have q35 := Grains.Proof.lower _ _ _ q17 (@Grains.Proof.head _ q18 1000000 _ (@Grains.Proof.tail _ _ 64 _ q16))
                                       have q36 := Grains.Proof.pre_pos _ 1 _ q35 Grains.Proof.eps_pos
                                       have q37 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q36 rfl
                                       have q38 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q26
                                       have q39 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q20 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                         (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                       have q40 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q34 q37 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q39 q38)
                                       have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q7) rfl
                                       have q42 := RankCircuits.Cash.Proof.preR q18 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q7)
                                       have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q42 rfl
                                       let q44 := RankCircuits.Cash.Proof.pre q18 1 q7
                                       have q45 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q7) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q44)
                                       have q46 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q41 q43 q45
                                       have q47 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q10 q40 q46
                                       have q48 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q49 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q4 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q18) q43
                                       have q50 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q44)
                                       have q51 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 d) (RankCircuits.Cash.Proof.normNeg _ _ _ q49 q48) q50
                                       have q52 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q51 le
                                       have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q3 q7) rfl
                                       have q54 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 2) q4 q53
                                       have q55 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q56 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 d) q55
                                       have q57 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q7) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps))
                                       have q58 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q54 q56 q57
                                       have q62 := fun (q1 : ¬2 * Nat.cast u ≤ d) => have q59 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q58 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                         have q60 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q52 q59 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q55 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
                                         have q61 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q47 q60 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                         (@RankCircuits.Cash.Proof.cLeaf ℝ _ q7 _ _ rfl) q48 q5) :); (RankCircuits.Cash.Proof.hfalse q61 :)
                                       exact Classical.byContradiction q62)))
  · push_cast
    exact p'

end OAI.NumberTheory.EllipticRank.Inv.Palette
