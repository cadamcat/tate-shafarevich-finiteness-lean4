-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.Execute.Checkpoint
public import OAI.NumberTheory.EllipticRank.Inv.Execute.Equity
public import OAI.NumberTheory.EllipticRank.Inv.Execute.Rebate

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Seal
variable {s : Seal W B} {x : State W}

open Book.Play
variable {r : B.Play}

variable {σ : r.Schedule} {i j k : ℕ} {c : P.Cargo}

/-- Cargo control along scheduled route. -/
structure Range (σ : r.Schedule) (c : P.Cargo) : Prop where
  on : B.On c
  card : c.card ≤ P.s.T^40
  vol : volume c ≤ 2 * σ.tank

theorem range_of_route (p : r.Route σ.first c i j k)
    (hi : i ≤ σ.units) (hj : j ≤ σ.units) :
    Range σ c :=
  ⟨p.on σ.on,(σ.route_card p hi hj).trans (by (set_option backward.isDefEq.respectTransparency false in
                                               let q2 := Scale.T P.s
                                               let q3 := q2 ^ 40
                                               let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                               have q5 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                               let q6 : ℝ := Nat.cast q2
                                               have q7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 1 1 q5) rfl
                                               have q8 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q7
                                               have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 2 1 q5) rfl
                                               have q10 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q8 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q6) q9
                                               have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 3 3 q5) rfl
                                               have q12 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q10 q11
                                               have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 6 1 q5) rfl
                                               have q14 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q12 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q6) q13
                                               have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 7 7 q5) rfl
                                               have q16 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q14 q15
                                               have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 14 1 q5) rfl
                                               have q18 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q16 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q6) q17
                                               have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 15 15 q5) rfl
                                               have q20 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q18 q19
                                               have q21 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q4 q2 30) q20
                                               have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 4 1 q5) rfl
                                               have q23 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q6 2 _ _ q8 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                 (@RankCircuits.Cash.Proof.preB ℝ _ q6 _ _ _ 2 2 q5) rfl)) (@RankCircuits.Cash.Proof.normAtom ℝ q4 q6) q22
                                               have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 5 5 q5) rfl
                                               have q25 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q23 q24
                                               have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 10 10 q5) rfl
                                               have q27 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q25 q26
                                               have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 20 20 q5) rfl
                                               have q29 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q27 q28
                                               have q30 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q4 q2 40) q29
                                               have q31 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q30 (@RankCircuits.Cash.Proof.normOne ℝ q4) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                               have q32 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               let q33 := RankCircuits.Cash.Proof.pre q6 40 RankCircuits.Cash.Proof.eps
                                               have q34 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q35 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                                               have q36 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q32 q34 q35
                                               have q37 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q3) RankCircuits.Cash.Proof.eps) _ _ q31 q36
                                               have q38 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q21 q37 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                               have q40 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                               have q41 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q40
                                               have q42 := Grains.Proof.lower _ _ _ q41 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                               have q43 := Grains.Proof.lower _ _ _ q42 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                               have q44 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                               have q45 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                               have q46 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q43 q44) (Grains.Proof.head _ _ _ _ q45)
                                               have q47 := Grains.Proof.step _ _ _ q46 (@Grains.Proof.head _ q6 1000000 _ (@Grains.Proof.tail _ _ 64 _ q45)) 30 40 _ 10 _ _ (Grains.Proof.nil q6) rfl
                                               let q48 := RankCircuits.Cash.Proof.pre q6 30 RankCircuits.Cash.Proof.eps
                                               have q49 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q43 q44) (Grains.Proof.head _ _ _ _ q45) 0 0 _ 10000000 q48 q33 q47 rfl
                                               have q50 := Grains.Proof.step _ _ _ q43 q44 0 0 _ 640000000 q48 q33 q49 rfl
                                               have q51 := Grains.Proof.step _ _ _ q42 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                 (Scale.grain P.s))))) 0 0 _ 20480000000 q48 q33 q50 rfl
                                               have q52 := Grains.Proof.step _ _ _ q41 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 655360000000 q48 q33 q51 rfl
                                               have q53 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 655360000000 q48 q33 q52 rfl
                                               let q54 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q33
                                               have q55 := Grains.Proof.repay 1000000 655360000000 13 q48 q33 (RankCircuits.Cash.Proof.node q54 (RankCircuits.Cash.Proof.leaf
                                                 ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q48)) (Grains.Proof.b_one 1000000 rfl) q53 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                               have q56 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                               have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q33) rfl
                                               have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q48) rfl
                                               let q59 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q48
                                               have q60 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q33) q59
                                               have q61 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q57 q58 q60
                                               have q62 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q55 q56 q61
                                               have q63 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                               have q64 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q62 q63 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q59 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                 (@RankCircuits.Cash.Proof.aj ℝ _ _ q59))
                                               have q65 := Grains.Proof.lower _ _ _ q46 (@Grains.Proof.head _ q6 1000000 _ (@Grains.Proof.tail _ _ 64 _ q45))
                                               have q66 := Grains.Proof.pre_pos _ 40 _ q65 Grains.Proof.eps_pos
                                               have q67 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q66 rfl
                                               have q68 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q54
                                               have q69 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q33 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                 (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                               have q70 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q54) q59
                                               have q71 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q69 q68) q70
                                               have q72 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q64 q67 q71
                                               have q74 := fun (q1 : (¬q2 ^ 30 ≤ q3 :)) => have q39 := (@RankCircuits.Cash.Proof.sendGap ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) q3 (q2 ^ 30 :) rfl
                                                 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q73 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q38 q39) q72
                                                 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q59 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q54 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q33 _ _ rfl) q35) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q48 _ _ rfl) q35) :); (RankCircuits.Cash.Proof.hfalse q73 :)
                                               exact Classical.byContradiction q74)),p.vol.trans_le σ.vol⟩

set_option maxHeartbeats 4000000 in
/-- Maintain simulation invariant across route step:
batch the job pool copies and carry; hence choose presentation and execute;
use equity update with net risk covered and target rebate bound. -/
theorem Checkpoint.step (game : r.Threat E) (fast : Bool) (m : ℕ) (carry : P.Cargo)
    (one : fast = false → m = 1) (lo : 0 < m) (hi : m ≤ σ.units)
    (few : i ≤ σ.units) (runs : count fast k ≤ P.s.l^2)
    (input : Range σ (carry + (m * stride P) • r.load fast))
    (output : Range σ (carry + (m * stride P) • r.unload fast))
    (prev : s.Checkpoint σ i j k x (carry + (m * stride P) • r.load fast)) :
    ∃ y, s.Checkpoint σ (slow fast i) (many fast m j) (count fast k) y
      (carry + (m * stride P) • r.unload fast) := by
  have hk : k ≤ P.s.l^2 := (Nat.le_add_right ..).trans runs
  have n := prev.near few hk
  obtain ⟨pad,rfl⟩ := SlotList.bag_onto carry
  rw [add_comm] at input prev
  rw [add_comm] at output ⊢

  let M := m * stride P
  have low : P.s.T^12 ≤ M := by unfold M stride; (set_option backward.isDefEq.respectTransparency false in
                                                  let q2 := Scale.T P.s ^ 12
                                                  let q3 := m * (q2 * P.s.l)
                                                  let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                  have q5 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast m)
                                                  have q6 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                  have q7 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ (@RankCircuits.Cash.Proof.normNatZero ℝ q4) (@RankCircuits.Cash.Proof.normOne ℝ q4) q6
                                                  have q8 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q9 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast 0) RankCircuits.Cash.Proof.eps) _ _ q7 q8
                                                  have q10 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast m) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf
                                                    ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                  have q11 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q5 q9 q10
                                                  have q12 := @RankCircuits.Cash.Proof.sendGap ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) 0 m rfl lo
                                                  have q13 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                  have q14 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q13
                                                  have q15 := Grains.Proof.lower _ _ _ q14 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                  have q16 := Grains.Proof.lower _ _ _ q15 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                  have q17 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                  have q18 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                  have q19 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q16 q17) (Grains.Proof.head _ _ _ _ q18)
                                                  have q20 := Grains.Proof.lower _ _ _ q19 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q18))
                                                  have q21 := Grains.Proof.pre_pos _ 12 _ q20 Grains.Proof.eps_pos
                                                  have q22 := Grains.Proof.pos (⟨1, 0, 0⟩) _ (Grains.Proof.pre_pos _ 1 _ q15 q21) rfl
                                                  have q23 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (Nat.cast m) 1 RankCircuits.Cash.Proof.eps)
                                                  let q24 : ℝ := Nat.cast (Scale.T P.s)
                                                  have q25 := RankCircuits.Cash.Proof.preR (Nat.cast P.s.l) _ _ _ 1 (RankCircuits.Cash.Proof.preR q24 _ _ _ 12 q23)
                                                  have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 (@Eq.refl Bool true)
                                                  let q27 := RankCircuits.Cash.Proof.pre q24 12 RankCircuits.Cash.Proof.eps
                                                  let q28 := RankCircuits.Cash.Proof.pre (Nat.cast P.s.l) 1 q27
                                                  have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q28) (@Eq.refl Bool true)
                                                  have q30 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q28) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast P.s.l) 1
                                                    (RankCircuits.Cash.Proof.pre q24 12 (RankCircuits.Cash.Proof.pre (Nat.cast m) 1 RankCircuits.Cash.Proof.eps))))
                                                  have q31 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q29 q26 q30
                                                  have q32 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q11 q12) q22 q31
                                                  have q33 := @RankCircuits.Cash.Rules.castNatPow ℝ q4 (Scale.T P.s) 12
                                                  have q34 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                                  have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q24 _ _ _ 1 1 q34) rfl
                                                  have q36 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q24 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q24)) q35
                                                  have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q24 _ _ _ 2 1 q34) rfl
                                                  have q38 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q36 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q24) q37
                                                  have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q24 _ _ _ 3 3 q34) rfl
                                                  have q40 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q38 q39
                                                  have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q24 _ _ _ 6 6 q34) rfl
                                                  have q42 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q40 q41
                                                  have q43 := @RankCircuits.Cash.Rules.castNatMul ℝ q4 q2 P.s.l
                                                  have q44 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast P.s.l)
                                                  have q45 := RankCircuits.Cash.Proof.preR (Nat.cast P.s.l) _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q4 q27)
                                                  have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 rfl
                                                  have q47 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@Eq.trans ℝ _ _ _ q33 q42) q44 q46
                                                  have q48 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q5 (Eq.trans q43 q47) q26
                                                  have q49 := Eq.trans (@RankCircuits.Cash.Rules.castNatMul ℝ _ m _) q48
                                                  have q50 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q49 (@RankCircuits.Cash.Proof.normOne ℝ q4) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                  have q51 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                                                  have q52 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (Nat.cast P.s.l) 1 (RankCircuits.Cash.Proof.pre q24 12 (RankCircuits.Cash.Proof.pre
                                                    (Nat.cast m) 1 RankCircuits.Cash.Proof.eps))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q53 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q8 q52 q51
                                                  have q54 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q3) RankCircuits.Cash.Proof.eps) _ _ q50 q53
                                                  have q55 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q33 q42) q54 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                  have q57 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                  have q58 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q27)
                                                  have q59 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (RankCircuits.Cash.Proof.right1 _ _ _ _ _ q52 q57) q58
                                                  have q60 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q27))
                                                    (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q28)
                                                  have q62 := Grains.Proof.step _ _ _ q19 (@Grains.Proof.head _ q24 1000000 _ (@Grains.Proof.tail _ _ 64 _ q18)) 12 12 _ 0 _ _ (Grains.Proof.nil q24) rfl
                                                  have q63 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q16 q17) (Grains.Proof.head _ _ _ _ q18) 0 0 _ 0 q27 q27 q62 rfl
                                                  have q64 := Grains.Proof.step _ _ _ q16 q17 0 0 _ 0 q27 q27 q63 rfl
                                                  have q65 := Grains.Proof.step _ _ _ q15 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                    (Scale.grain P.s))))) 0 0 _ 0 q27 q27 q64 rfl
                                                  have q66 := Grains.Proof.step _ _ _ q14 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 1 _ 1 q27 q27 q65 rfl
                                                  have q67 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q13 0 0 _ 1 q27 q28 q66 rfl
                                                  have q68 := Grains.Proof.repay 1000000 1 1 q27 q28 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q27) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q28))
                                                    (Grains.Proof.b_one 1000000 rfl) q67 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                  have q69 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999⟩) rfl
                                                  have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q27) rfl
                                                  have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q28) rfl
                                                  have q72 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q70 q71 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                  have q73 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q68 q69 q72
                                                  have q74 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                                  have q75 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q73 q74 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                    (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                  have q76 := Grains.Proof.pos (⟨999999, 0, 999999⟩) _ (Grains.Proof.pre_pos _ 1 _ q15 q21) rfl
                                                  have q77 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q28 (⟨1, 0, 999999⟩) (⟨999999, 0, 999999⟩) (⟨1, 0, 0⟩) rfl
                                                  have q78 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q27))
                                                    (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q28)
                                                  have q79 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q75 q76 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q77 q78)
                                                  have q81 := fun (q1 : ¬q2 ≤ q3) => have q56 := (@RankCircuits.Cash.Proof.sendGap ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) q3 q2 rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                                    have q61 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q32 (RankCircuits.Cash.Proof.certify _ _ _ _ q55 q56)
                                                    (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q59 q60) :); have q80 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q61 q79
                                                    (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
                                                    (@RankCircuits.Cash.Proof.cLeaf ℝ _ q27 _ _ (@Eq.refl Bool true)) q51) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q28 _ _ (@Eq.refl Bool true)) q51) :); (RankCircuits.Cash.Proof.hfalse q80 :)
                                                  exact Classical.byContradiction q81)
  have high : M ≤ P.s.T^30 := by unfold M stride; (set_option backward.isDefEq.respectTransparency false in
                                                   let q2 := Scale.T P.s
                                                   let q3 := q2 ^ 12 * P.s.l
                                                   let q4 := m * q3
                                                   let q5 := q2 ^ 30
                                                   let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                   have q7 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Nat.cast m)
                                                   have q8 := @RankCircuits.Cash.Rules.castNatMul ℝ q6 (q2 ^ 12 :) P.s.l
                                                   have q9 := @RankCircuits.Cash.Proof.epsL ℝ q6 RankCircuits.Cash.Proof.eps
                                                   let q10 : ℝ := Nat.cast q2
                                                   have q11 := @RankCircuits.Cash.Proof.preB _ q6 q10 _ _ _ 1 1 q9
                                                   have q12 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 rfl
                                                   have q13 := @RankCircuits.Cash.Proof.normPowOne _ q6 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q10)
                                                   have q14 := @RankCircuits.Cash.Proof.powDouble _ q6 _ _ _ _ q13 q12
                                                   have q15 := @RankCircuits.Cash.Proof.preB _ q6 q10 _ _ _ 2 1 q9
                                                   have q16 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
                                                   have q17 := @RankCircuits.Cash.Proof.powSucc _ q6 _ _ _ _ _ q14 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q10) q16
                                                   have q18 := @RankCircuits.Cash.Proof.preB _ q6 q10 _ _ _ 3 3 q9
                                                   have q19 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
                                                   have q20 := @RankCircuits.Cash.Proof.powDouble _ q6 _ _ _ _ q17 q19
                                                   have q21 := @RankCircuits.Cash.Proof.preB _ q6 q10 _ _ _ 6 6 q9
                                                   have q22 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
                                                   have q23 := @RankCircuits.Cash.Proof.powDouble _ q6 _ _ _ _ q20 q22
                                                   have q24 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q6 q2 12) q23
                                                   let q25 : ℝ := Nat.cast P.s.l
                                                   let q26 := RankCircuits.Cash.Proof.pre q10 (nat_lit 12) RankCircuits.Cash.Proof.eps
                                                   have q27 := @RankCircuits.Cash.Proof.preR _ q6 q25 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q26)
                                                   have q28 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
                                                   have q29 := @RankCircuits.Cash.Proof.normMul _ q6 _ _ _ _ _ q24 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q25) q28
                                                   let q30 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast m) (nat_lit 1) RankCircuits.Cash.Proof.eps
                                                   have q31 := @RankCircuits.Cash.Proof.preR _ q6 q10 _ _ _ 12 (@RankCircuits.Cash.Proof.epsR ℝ q6 q30)
                                                   have q32 := @RankCircuits.Cash.Proof.preR _ q6 q25 _ _ _ 1 q31
                                                   have q33 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 (@Eq.refl Bool true)
                                                   have q34 := @RankCircuits.Cash.Proof.normMul _ q6 _ _ _ _ _ q7 (Eq.trans q8 q29) q33
                                                   let q35 := RankCircuits.Cash.Proof.pre q25 (nat_lit 1) (RankCircuits.Cash.Proof.pre q10 (nat_lit 12) q30)
                                                   let q36 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q35
                                                   have q37 := @Eq.trans ℝ (Nat.cast q4) (Nat.cast m * Nat.cast q3) q36 (@RankCircuits.Cash.Rules.castNatMul ℝ q6 m q3) q34
                                                   have q38 := @RankCircuits.Cash.Proof.preB _ q6 q10 _ _ _ 7 7 q9
                                                   have q39 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 rfl
                                                   have q40 := @RankCircuits.Cash.Proof.preB _ q6 q10 _ _ _ 6 1 q9
                                                   have q41 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
                                                   have q42 := @RankCircuits.Cash.Proof.powSucc _ q6 _ _ _ _ _ q20 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q10) q41
                                                   have q43 := @RankCircuits.Cash.Proof.powDouble _ q6 _ _ _ _ q42 q39
                                                   have q44 := @RankCircuits.Cash.Proof.preB _ q6 q10 _ _ _ 14 1 q9
                                                   have q45 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q44 rfl
                                                   have q46 := @RankCircuits.Cash.Proof.powSucc _ q6 _ _ _ _ _ q43 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q10) q45
                                                   have q47 := @RankCircuits.Cash.Proof.preB _ q6 q10 _ _ _ 15 15 q9
                                                   have q48 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q47 rfl
                                                   have q49 := @RankCircuits.Cash.Proof.powDouble _ q6 _ _ _ _ q46 q48
                                                   have q50 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q6 q2 30) q49
                                                   let q51 := RankCircuits.Cash.Proof.pre q10 (nat_lit 30) RankCircuits.Cash.Proof.eps
                                                   let q52 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q51
                                                   have q53 := @RankCircuits.Cash.Proof.ajs ℝ q6 q52 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                   have q54 := @RankCircuits.Cash.Proof.normAdd _ q6 _ RankCircuits.Cash.Proof.eps _ _ _ q50 (@RankCircuits.Cash.Proof.normOne ℝ q6) q53
                                                   have q55 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q56 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q57 := @RankCircuits.Cash.Proof.azl ℝ q6 RankCircuits.Cash.Proof.z
                                                   have q58 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q55 q56 q57
                                                   have q59 := @RankCircuits.Cash.Proof.normNeg _ q6 (RankCircuits.Cash.Proof.node (Nat.cast q5) RankCircuits.Cash.Proof.eps) _ _ q54 q58
                                                   have q60 := @RankCircuits.Cash.Proof.ajs ℝ q6 q36 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                   let q61 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q51
                                                   have q62 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q36) q61
                                                   have q63 := @RankCircuits.Cash.Proof.right0 _ q6 _ _ _ _ _ q60 q62
                                                   have q64 := @RankCircuits.Cash.Proof.normSub _ q6 _ _ _ _ _ q37 q59 q63
                                                   have q67 := @RankCircuits.Cash.Proof.sendCmp ℝ q6 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge m σ.units hi
                                                   have q68 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Nat.cast σ.units)
                                                   have q69 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q70 := @RankCircuits.Cash.Proof.normNeg _ q6 _ _ _ q7 q69
                                                   let q71 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast σ.units) (nat_lit 1) RankCircuits.Cash.Proof.eps
                                                   have q72 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q71) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q30)
                                                   have q73 := @RankCircuits.Cash.Proof.normSub _ q6 _ _ _ _ _ q68 q70 q72
                                                   have q74 := @RankCircuits.Cash.Proof.certify _ q6 _ _ _ _ q73 q67
                                                   have q75 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                   have q76 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q75
                                                   have q77 := Grains.Proof.lower _ _ _ q76 (@Grains.Proof.head _ q25 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                   have q78 := Grains.Proof.lower _ _ _ q77 (@Grains.Proof.head q25 _ 32 _ (@Grains.Proof.tail _ q25 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                   have q79 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail q25 _ 32 _ (@Grains.Proof.tail _ q25 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                   have q80 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail q25 _ 32 _ (@Grains.Proof.tail _ q25 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                   have q81 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q78 q79) (Grains.Proof.head _ _ _ _ q80)
                                                   have q82 := Grains.Proof.lower _ _ _ q81 (@Grains.Proof.head _ q10 1000000 _ (@Grains.Proof.tail _ _ 64 _ q80))
                                                   have q83 := Grains.Proof.pre_pos _ 12 _ q82 Grains.Proof.eps_pos
                                                   have q84 := Grains.Proof.pos (⟨1, 0, 0⟩) _ (Grains.Proof.pre_pos _ 1 _ q77 q83) rfl
                                                   have q85 := @RankCircuits.Cash.Proof.preR _ q6 q10 _ _ _ 12 (@RankCircuits.Cash.Proof.epsR ℝ q6 q71)
                                                   have q86 := @RankCircuits.Cash.Proof.preR _ q6 q25 _ _ _ 1 q85
                                                   have q87 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q86 (@Eq.refl Bool true)
                                                   have q88 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q32 rfl
                                                   let q89 := RankCircuits.Cash.Proof.pre q25 (nat_lit 1) (RankCircuits.Cash.Proof.pre q10 (nat_lit 12) q71)
                                                   let q90 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q89
                                                   have q91 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q35) q90
                                                   have q92 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q88 q87 q91
                                                   have q93 := @RankCircuits.Cash.Proof.hmul _ q6 _ _ _ _ _ q74 q84 q92
                                                   have q94 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q61
                                                   have q95 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q96 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                   have q97 := @RankCircuits.Cash.Proof.left1 ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q36 (RankCircuits.Cash.Proof.leaf
                                                     ⟨0, 1, 0⟩ q35) RankCircuits.Cash.Proof.z (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q95 q96
                                                   have q98 := @RankCircuits.Cash.Proof.left0 _ q6 _ _ _ _ _ q97 q94
                                                   let q99 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) q61
                                                   have q100 := @RankCircuits.Cash.Proof.right0 _ q6 _ _ _ _ _ q98 (@RankCircuits.Cash.Proof.aj ℝ q6 q99 q90)
                                                   let q102 : ℝ := Nat.cast P.s.G
                                                   have q103 := @RankCircuits.Cash.Proof.preB _ q6 q102 _ _ _ 2 2 q9
                                                   have q104 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q103 rfl
                                                   have q105 := @RankCircuits.Cash.Proof.preB _ q6 q102 _ _ _ 1 1 q9
                                                   have q106 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q105 rfl
                                                   have q107 := @RankCircuits.Cash.Proof.normPowOne _ q6 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q102)
                                                   have q108 := @RankCircuits.Cash.Proof.powDouble _ q6 _ _ _ _ q107 q106
                                                   have q109 := @RankCircuits.Cash.Proof.powDouble _ q6 _ _ _ _ q108 q104
                                                   have q110 := @RankCircuits.Cash.Proof.preB _ q6 q102 _ _ _ 4 4 q9
                                                   have q111 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q110 rfl
                                                   have q112 := @RankCircuits.Cash.Proof.powDouble _ q6 _ _ _ _ q109 q111
                                                   have q113 := @RankCircuits.Cash.Proof.preB _ q6 q102 _ _ _ 8 1 q9
                                                   have q114 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q113 rfl
                                                   have q115 := @RankCircuits.Cash.Proof.powSucc _ q6 _ _ _ _ _ q112 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q102) q114
                                                   have q116 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q6 P.s.G 9) q115
                                                   have q117 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q71 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q118 := @RankCircuits.Cash.Proof.normNeg _ q6 _ _ _ q68 q117
                                                   have q119 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q102 9 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf
                                                     ⟨0, 1, 0⟩ q71)
                                                   have q120 := @RankCircuits.Cash.Proof.normSub _ q6 _ _ _ _ _ q116 q118 q119
                                                   have q121 := @RankCircuits.Cash.Proof.sendCmp ℝ q6 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge σ.units (P.s.G ^ 9 :) (@Schedule.few P B r σ)
                                                   have q122 := @RankCircuits.Cash.Proof.certify _ q6 _ _ _ _ q120 q121
                                                   have q123 := @RankCircuits.Cash.Proof.preL _ q6 q102 _ _ _ 9 (@RankCircuits.Cash.Proof.epsL ℝ q6 q26)
                                                   have q124 := @RankCircuits.Cash.Proof.preR _ q6 q25 _ _ _ 1 q123
                                                   have q125 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q124 (@Eq.refl Bool true)
                                                   have q126 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q86 rfl
                                                   let q127 := RankCircuits.Cash.Proof.pre q102 (nat_lit 9) q26
                                                   let q128 := RankCircuits.Cash.Proof.pre q25 (nat_lit 1) q127
                                                   let q129 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q128
                                                   have q130 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q89) q129
                                                   have q131 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q126 q125 q130
                                                   have q132 := @RankCircuits.Cash.Proof.hmul _ q6 _ _ _ _ _ q122 q84 q131
                                                   have q133 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q89 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q134 := @RankCircuits.Cash.Proof.right1 ℝ q6 q129 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q89) q90 RankCircuits.Cash.Proof.z q129 q133 (@RankCircuits.Cash.Proof.azr ℝ q6 q129)
                                                   have q135 := @RankCircuits.Cash.Proof.left1 _ q6 _ _ _ _ _ q134 (@RankCircuits.Cash.Proof.aj ℝ q6 q99 q129)
                                                   have q137 := Grains.Proof.step _ _ _ q81 (@Grains.Proof.head _ q10 1000000 _ (@Grains.Proof.tail q102 _ 64 _ q80)) 12 30 _ 18 _ _ (Grains.Proof.nil q10) rfl
                                                   have q138 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q78 q79) (Grains.Proof.head _ _ _ _ q80) 0 0 _ 18000000 q26 q51 q137 rfl
                                                   have q139 := Grains.Proof.step _ _ _ q78 q79 9 0 _ 1151999991 q26 q51 q138 rfl
                                                   have q140 := Grains.Proof.step _ _ _ q77 (@Grains.Proof.head q25 _ 32 _ (@Grains.Proof.tail _ q25 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                     (Scale.grain P.s))))) 0 0 _ 36863999712 q127 q51 q139 rfl
                                                   have q141 := Grains.Proof.step _ _ _ q76 (@Grains.Proof.head _ q25 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 1 0 _ 1179647990783 q127 q51 q140 rfl
                                                   have q142 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q75 0 0 _ 1179647990783 q128 q51 q141 rfl
                                                   let q143 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000, d := nat_lit 0 } q128
                                                   have q144 := Grains.Proof.repay 1000000 1179647990783 13 q128 q51 (RankCircuits.Cash.Proof.node q52 q143) (Grains.Proof.b_one 1000000 rfl) q142 (@Eq.refl Bool true)
                                                     (@RankCircuits.Cash.Proof.ajs ℝ q6 q143 q52)
                                                   have q145 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                   have q146 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                     (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q51) rfl
                                                   have q147 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                     (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q128) (@Eq.refl Bool true)
                                                   let q148 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 999999999999999999999999999999999999999999999999999999999999999999999999999999 } q51
                                                   let q149 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q128
                                                   have q150 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q146 q147 (@RankCircuits.Cash.Proof.aj ℝ q6 q148 q149)
                                                   have q151 := @RankCircuits.Cash.Proof.hmul _ q6 _ _ _ _ _ q144 q145 q150
                                                   have q152 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                                   have q153 := @RankCircuits.Cash.Proof.ajs ℝ q6 q148 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                   have q154 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q148) q149
                                                   have q155 := @RankCircuits.Cash.Proof.left0 _ q6 _ _ _ _ _ q153 q154
                                                   have q156 := @RankCircuits.Cash.Proof.hadd _ q6 RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q151 q152 q155
                                                   have q157 := Grains.Proof.pre_pos _ 30 _ q82 Grains.Proof.eps_pos
                                                   have q158 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q157 rfl
                                                   have q159 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q52
                                                   have q160 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q51 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                     (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                                   have q161 := @RankCircuits.Cash.Proof.left1 _ q6 _ _ _ _ _ q160 q159
                                                   have q162 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q52) q149
                                                   have q163 := @RankCircuits.Cash.Proof.left0 _ q6 _ _ _ _ _ q161 q162
                                                   have q164 := @RankCircuits.Cash.Proof.hadd _ q6 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q156 q158 q163
                                                   have q165 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q166 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q51 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q167 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q165 q166 q57
                                                   have q168 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q128 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q169 := @RankCircuits.Cash.Proof.both ℝ q6 q99 q129 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                     ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q52) q149 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q167 q168 q57
                                                   have q171 := fun (q1 : ¬q4 ≤ q5) => have q65 := (@RankCircuits.Cash.Proof.sendGap ℝ q6 ℕ (RankCircuits.Cash.embeddingNat ℝ) q5 q4 rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                                     have q66 := (@RankCircuits.Cash.Proof.certify ℝ q6 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.Proof.node (Nat.cast q5) RankCircuits.Cash.Proof.eps) (Nat.cast q4)
                                                     (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q36) q61) q64 q65 :);
                                                     have q101 := (@RankCircuits.Cash.Proof.hadd _ q6 _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q66 q93 q100 :);
                                                     have q136 := (@RankCircuits.Cash.Proof.hadd _ q6 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q101 q132 q135 :);
                                                     have q170 := (@RankCircuits.Cash.Proof.hadd _ q6 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q136 q164 q169 :); (@RankCircuits.Cash.Proof.hfalse _ q6 q170 :)
                                                   exact Classical.byContradiction q171)
  let p := s.batch r fast M pad
  have on := input.on.sub le_add_self
  have size : pad.size ≤ P.s.T^40 :=
    pad.card_bag.symm.trans_le ((Multiset.card_le_card le_add_self).trans input.card)
  have cover := s.batch_cover r fast M pad high on size

  have act := s.batch_act r fast M pad
  have b : s.Frame p.b := s.frame act.1 input.on input.card
  have d : s.Frame p.result := s.frame act.2 output.on output.card
  have vol : p.shape.vol ≤ 2 * σ.tank := act.1.vol.trans_le input.vol
  -- Present against the batch's own input; execute; present output.
  obtain ⟨a,free,q,err,-⟩ := prev.holds p.b act.1
  obtain ⟨y,z,t,g⟩ := Seal.act (prev.close_enough few hk) free b d
    (by (set_option backward.isDefEq.respectTransparency false in
         let qq2 := Scale.H P.s
         have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
         let qq4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
         have qq5 := @RankCircuits.Cash.Proof.normAtom ℝ qq4 (Shape.vol (Op.shape p))
         have qq6 := @RankCircuits.Cash.Proof.epsL ℝ qq4 RankCircuits.Cash.Proof.eps
         have qq7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) qq6 rfl
         have qq8 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq4 4) qq7
         let qq9 := RankCircuits.Cash.Proof.pre qq2 1 RankCircuits.Cash.Proof.eps
         have qq10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq9) rfl
         have qq11 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 qq2) qq8 qq10
         have qq12 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq4 qq2 4) qq11
         have qq13 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq9 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
         have qq14 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq5 (RankCircuits.Cash.Proof.normNeg _ _ _ qq12 qq13) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
         have qq16 := @RankCircuits.Cash.Proof.normAtom ℝ qq4 (Schedule.tank σ)
         let qq17 := RankCircuits.Cash.Proof.pre (Schedule.tank σ) 1 RankCircuits.Cash.Proof.eps
         have qq18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq17) rfl
         have qq19 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq4 2) qq16 qq18
         have qq20 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 (RankCircuits.Cash.Proof.pre (Shape.vol (Op.shape p)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq21 := @RankCircuits.Cash.Proof.ajs ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq17) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Shape.vol (Op.shape p)) 1 RankCircuits.Cash.Proof.eps))
         have qq22 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq19 (RankCircuits.Cash.Proof.normNeg _ _ _ qq5 qq20) qq21
         have qq23 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq22 vol
         let qq25 : ℝ := Nat.cast (Scale.T P.s)
         have qq26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq25 _ _ _ 2 2 qq6) rfl
         have qq27 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ _ 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _))
           (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ _ _ _ _ 1 1 qq6) rfl)) qq26
         have qq28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq25 _ _ _ 4 1 qq6) rfl
         have qq29 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq27 (@RankCircuits.Cash.Proof.normAtom ℝ qq4 qq25) qq28
         have qq30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq25 _ _ _ 5 5 qq6) rfl
         have qq31 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq29 qq30
         have qq32 := RankCircuits.Cash.Proof.preB qq25 _ _ _ 10 10 qq6
         have qq33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq32 rfl
         have qq34 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq31 qq33
         have qq35 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         let qq36 := RankCircuits.Cash.Proof.pre qq25 20 RankCircuits.Cash.Proof.eps
         have qq37 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq36) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq17)
         have qq38 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq34 (RankCircuits.Cash.Proof.normNeg _ _ _ qq16 qq35) qq37
         have qq39 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq38 (@Schedule.tank_le P B r σ)
         have qq40 := Grains.Proof.pos (⟨2, 0, 0⟩) _ Grains.Proof.eps_pos rfl
         have qq41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq36) rfl
         have qq42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq17) rfl
         have qq43 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq41 qq42 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
         have qq44 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq39 qq40 qq43
         have qq46 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
         have qq47 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) qq46
         have qq48 := Grains.Proof.lower _ _ _ qq47 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
         have qq49 := Grains.Proof.lower _ _ _ qq48 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
         have qq50 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
         have qq51 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
         have qq52 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ qq49 qq50) (Grains.Proof.head _ _ _ _ qq51)
         have qq53 := Grains.Proof.lower _ _ _ qq52 (@Grains.Proof.head _ qq25 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq51))
         have qq54 := Grains.Proof.lower _ _ _ qq53 (@Grains.Proof.head qq25 _ 1000000 _ (@Grains.Proof.tail _ qq25 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq51)))
         have qq55 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail qq25 _ 1000000 _ (@Grains.Proof.tail _ qq25 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq51)))
         have qq56 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail qq25 _ 1000000 _ (@Grains.Proof.tail _ qq25 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq51)))
         have qq57 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ qq54 qq55) (Grains.Proof.head _ _ _ _ qq56) 0 1 _ 1 _ _ (Grains.Proof.nil qq2) rfl
         have qq58 := Grains.Proof.step _ _ _ qq54 qq55 0 0 _ 1000000 RankCircuits.Cash.Proof.eps qq9 qq57 rfl
         have qq59 := Grains.Proof.step _ _ _ qq53 (@Grains.Proof.head qq25 _ 1000000 _ (@Grains.Proof.tail _ qq25 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq51))) 0 0 _ 1000000000000 RankCircuits.Cash.Proof.eps qq9 qq58 rfl
         have qq60 := Grains.Proof.step _ _ _ qq52 (@Grains.Proof.head _ qq25 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq51)) 20 0 _ 999999999999999980 RankCircuits.Cash.Proof.eps qq9 qq59 rfl
         have qq61 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ qq49 qq50) (Grains.Proof.head _ _ _ _ qq51) 0 0 _ 999999999999999980000000 qq36 qq9 qq60 rfl
         have qq62 := Grains.Proof.step _ _ _ qq49 qq50 0 0 _ 63999999999999998720000000 qq36 qq9 qq61 rfl
         have qq63 := Grains.Proof.step _ _ _ qq48 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2047999999999999959040000000 qq36 qq9 qq62 rfl
         have qq64 := Grains.Proof.step _ _ _ qq47 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65535999999999998689280000000 qq36 qq9 qq63 rfl
         have qq65 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 65535999999999998689280000000 qq36 qq9 qq64 rfl
         have qq66 := Grains.Proof.repay 1000000 65535999999999998689280000000 13 qq36 qq9 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
           ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ qq36) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq9)) (Grains.Proof.b_one 1000000 rfl) qq65 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
         have qq67 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
         have qq68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
           (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq36) rfl
         have qq69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
           (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq9) rfl
         let qq70 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq36
         have qq71 := @RankCircuits.Cash.Proof.aj ℝ qq4 qq70 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ qq9)
         have qq72 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq68 qq69 qq71
         have qq73 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq66 qq67 qq72
         have qq74 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ qq54 qq55) (Grains.Proof.head _ _ _ _ qq56)
         have qq75 := Grains.Proof.pre_pos _ 1 _ qq74 Grains.Proof.eps_pos
         have qq76 := Grains.Proof.pos (⟨124999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ qq75 rfl
         have qq77 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 qq9 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
           (⟨124999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 3⟩) rfl
         have qq78 := @RankCircuits.Cash.Proof.aj ℝ qq4 qq70 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 3⟩ qq9)
         have qq79 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq77 qq78
         have qq80 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq73 qq76 qq79
         have qq82 := fun (qq1 : ¬Shape.vol (Op.shape p) ≤ qq2 / 4) => have qq15 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq14 (RankCircuits.Cash.Proof.negLE _ _ _ qq1) :);
           have qq24 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq15 qq23 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ qq20 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
           have qq45 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq24 qq44 (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
           (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq17 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
           have qq81 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq45 qq80 (@RankCircuits.Cash.Proof.both ℝ _ _ _ qq70 _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq36 _ _ rfl)
           (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq9 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse qq81 :)
         exact Classical.byContradiction qq82))
  refine ⟨y,(prev.close.trans g.below).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                 let qq2 : ℝ := Nat.cast (Scale.T P.s)
                                                 let qq3 := qq2 ^ 45
                                                 have qq4 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                 have qq5 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) qq4
                                                 have qq6 := Grains.Proof.lower _ _ _ qq5 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                 have qq7 := Grains.Proof.lower _ _ _ qq6 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                 have qq8 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                 have qq9 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                 have qq10 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ qq7 qq8) (Grains.Proof.head _ _ _ _ qq9)
                                                 have qq11 := Grains.Proof.lower _ _ _ qq10 (@Grains.Proof.head _ qq2 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq9))
                                                 have qq12 := Grains.Proof.pre_pos _ 45 _ qq11 Grains.Proof.eps_pos
                                                 let qq13 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                 have qq14 := @RankCircuits.Cash.Proof.epsL ℝ qq13 RankCircuits.Cash.Proof.eps
                                                 have qq15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq2 _ _ _ 1 1 qq14) rfl
                                                 have qq16 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ qq2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ qq2)) qq15
                                                 have qq17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq2 _ _ _ 2 2 qq14) rfl
                                                 have qq18 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq16 qq17
                                                 have qq19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq2 _ _ _ 4 1 qq14) rfl
                                                 have qq20 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq18 (@RankCircuits.Cash.Proof.normAtom ℝ qq13 qq2) qq19
                                                 have qq21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq2 _ _ _ 5 5 qq14) rfl
                                                 have qq22 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq20 qq21
                                                 have qq23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq2 _ _ _ 10 1 qq14) rfl
                                                 have qq24 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq22 (@RankCircuits.Cash.Proof.normAtom ℝ qq13 qq2) qq23
                                                 have qq25 := RankCircuits.Cash.Proof.preB qq2 _ _ _ 11 11 qq14
                                                 have qq26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq25 rfl
                                                 have qq27 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq24 qq26
                                                 have qq28 := RankCircuits.Cash.Proof.preB qq2 _ _ _ 22 22 qq14
                                                 have qq29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq28 rfl
                                                 have qq30 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq27 qq29
                                                 have qq31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq2 _ _ _ 44 1 qq14) rfl
                                                 have qq32 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq30 (@RankCircuits.Cash.Proof.normAtom ℝ qq13 qq2) qq31
                                                 let qq33 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast i) 1 RankCircuits.Cash.Proof.eps
                                                 have qq34 := RankCircuits.Cash.Proof.preR qq2 _ _ _ 45 (@RankCircuits.Cash.Proof.epsR ℝ qq13 qq33)
                                                 have qq35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq34 rfl
                                                 let qq36 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast k) 1 RankCircuits.Cash.Proof.eps
                                                 have qq37 := RankCircuits.Cash.Proof.preR qq2 _ _ _ 45 (@RankCircuits.Cash.Proof.epsR ℝ qq13 qq36)
                                                 have qq38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq37 rfl
                                                 let qq39 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qq2 45 qq33)
                                                 let qq40 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qq2 45 qq36)
                                                 have qq41 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq35 qq38 (@RankCircuits.Cash.Proof.aj ℝ qq13 qq39 qq40)
                                                 have qq42 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                                   (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) qq32 qq41
                                                 have qq43 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ qq42 qq32 (@RankCircuits.Cash.Proof.left0 ℝ _ qq39 qq40 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ qq39 _)
                                                   (@RankCircuits.Cash.Proof.aj ℝ _ _ qq40))
                                                 let qq44 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (slow fast i)) 1 RankCircuits.Cash.Proof.eps
                                                 have qq45 := RankCircuits.Cash.Proof.preR qq2 _ _ _ 45 (@RankCircuits.Cash.Proof.epsR ℝ qq13 qq44)
                                                 have qq46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq45 rfl
                                                 let qq47 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (count fast k)) 1 RankCircuits.Cash.Proof.eps
                                                 have qq48 := RankCircuits.Cash.Proof.preR qq2 _ _ _ 45 (@RankCircuits.Cash.Proof.epsR ℝ qq13 qq47)
                                                 have qq49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq48 rfl
                                                 let qq50 := RankCircuits.Cash.Proof.pre qq2 45 qq44
                                                 let qq51 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq50
                                                 let qq52 := RankCircuits.Cash.Proof.pre qq2 45 qq47
                                                 let qq53 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq52
                                                 have qq54 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq46 qq49 (@RankCircuits.Cash.Proof.aj ℝ qq13 qq51 qq53)
                                                 have qq55 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                                   (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) qq32 qq54
                                                 have qq56 := @RankCircuits.Cash.Proof.cLeaf ℝ qq13 qq50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have qq57 := @RankCircuits.Cash.Proof.cLeaf ℝ qq13 qq52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have qq58 := @RankCircuits.Cash.Proof.azl ℝ qq13 RankCircuits.Cash.Proof.z
                                                 let qq59 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq50
                                                 let qq60 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq52
                                                 have qq61 := @RankCircuits.Cash.Proof.both ℝ _ qq51 qq53 qq59 qq60 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq56 qq57 qq58
                                                 have qq62 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq43 (RankCircuits.Cash.Proof.normNeg _ _ _ qq55 qq61) (@RankCircuits.Cash.Proof.both ℝ _ _ qq40 qq59 qq60 _ _ _
                                                   (@RankCircuits.Cash.Proof.left0 ℝ _ qq39 _ qq59 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ qq39 qq59) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ qq40 qq60)
                                                   (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                 have qq64 := @RankCircuits.Cash.Proof.epsR ℝ qq13 (RankCircuits.Cash.Proof.pre qq2 45 RankCircuits.Cash.Proof.eps)
                                                 have qq65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq64 rfl
                                                 have qq66 := RankCircuits.Cash.Proof.preL qq2 _ _ _ 45 (@RankCircuits.Cash.Proof.epsL ℝ qq13 qq44)
                                                 have qq67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq66 rfl
                                                 have qq68 := RankCircuits.Cash.Proof.preL qq2 _ _ _ 45 (@RankCircuits.Cash.Proof.epsL ℝ qq13 qq33)
                                                 have qq69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq68 rfl
                                                 have qq70 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq67 qq69 (@RankCircuits.Cash.Proof.ajs ℝ qq13 qq59 qq39)
                                                 have qq71 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq65 qq70 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                 have qq72 := RankCircuits.Cash.Proof.preL qq2 _ _ _ 45 (@RankCircuits.Cash.Proof.epsL ℝ qq13 qq47)
                                                 have qq73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq72 rfl
                                                 have qq74 := RankCircuits.Cash.Proof.preL qq2 _ _ _ 45 (@RankCircuits.Cash.Proof.epsL ℝ qq13 qq36)
                                                 have qq75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq74 rfl
                                                 have qq76 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq73 qq75 (@RankCircuits.Cash.Proof.ajs ℝ qq13 qq60 qq40)
                                                 have qq77 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq71 qq76 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                 have qq79 := @RankCircuits.Cash.Rules.castNatAdd ℝ qq13 (i + k) 1
                                                 have qq80 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.castNatAdd ℝ _ i k) (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _
                                                   (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))) (@RankCircuits.Cash.Proof.normNat ℝ qq13 1)
                                                   (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                 have qq81 := @RankCircuits.Cash.Rules.castNatAdd ℝ qq13 (slow fast i) (count fast k)
                                                 have qq82 := Eq.trans qq81 (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                                   (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                 have qq83 := @RankCircuits.Cash.Proof.cLeaf ℝ qq13 qq44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have qq84 := @RankCircuits.Cash.Proof.cLeaf ℝ qq13 qq47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have qq85 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq83 qq84 qq58
                                                 have qq86 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans qq79 qq80) (RankCircuits.Cash.Proof.normNeg _ _ _ qq82 qq85) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                   (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                   (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                 have qq87 := @RankCircuits.Cash.Proof.sendCmp ℝ qq13 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.eq (slow fast i + count fast k) (i + k + 1) (count_inc fast i k)
                                                 have qq88 := RankCircuits.Cash.Proof.certify _ _ _ _ qq86 qq87
                                                 have qq89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq14 rfl
                                                 have qq90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq13 qq44) rfl
                                                 have qq91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq13 qq33) rfl
                                                 have qq92 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq90 qq91 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                 let qq93 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq44) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq33)
                                                 have qq94 := @RankCircuits.Cash.Proof.aj ℝ qq13 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq93
                                                 have qq95 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq89 qq92 qq94
                                                 have qq96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq13 qq47) rfl
                                                 have qq97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq13 qq36) rfl
                                                 have qq98 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq96 qq97 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                 have qq99 := @RankCircuits.Cash.Proof.aj ℝ qq13 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq93) (RankCircuits.Cash.Proof.node
                                                   (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq47) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq36))
                                                 have qq100 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq95 qq98 qq99
                                                 have qq101 := @RankCircuits.Cash.Proof.cLeaf ℝ qq13 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have qq102 := @RankCircuits.Cash.Proof.cLeaf ℝ qq13 qq44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have qq103 := @RankCircuits.Cash.Proof.cLeaf ℝ qq13 qq33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have qq104 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq102 qq103 qq58
                                                 have qq105 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq101 qq104 qq58
                                                 have qq106 := @RankCircuits.Cash.Proof.cLeaf ℝ qq13 qq47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have qq107 := @RankCircuits.Cash.Proof.cLeaf ℝ qq13 qq36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have qq108 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq106 qq107 qq58
                                                 have qq109 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq105 qq108 qq58
                                                 have qq111 := fun (qq1 : ¬(Nat.cast i + Nat.cast k) * qq3 + qq3 ≤ (Nat.cast (slow fast i) + Nat.cast (count fast k)) * qq3) =>
                                                   have qq63 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq62 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ qq1) :); have qq78 := (Grains.Proof.reduce _ _ _ _
                                                   (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq12 rfl) qq63 qq77 :); have qq110 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq78 (RankCircuits.Cash.Proof.heqMul _ _ _ qq88 qq100) qq109 :);
                                                   (RankCircuits.Cash.Proof.hfalse qq110 :)
                                                 exact Classical.byContradiction qq111)),
    prev.gap.zero_trans g.gap,Seal.holds (t.one p.shape) p.result act.2 g.post ?_ ?_
      (fun _ => g.heroes)⟩

  · -- Compare against new allowance, first still valued with old target.
    refine le_trans ?_ (s.allowance_mono σ _ _ _ n g.gap)
    rw [allowance_step _ _ _ _ _ _ _ _ one]
    refine le_trans ?_ (add_le_add (sub_le_sub (add_le_add q le_rfl) le_rfl) le_rfl)
    refine g.equity σ.tank_ge vol n b d (err.trans (haze_le few hk)) runs ?_ cover ?_
    · split
      · exact le_rfl
      · exact mul_nonneg (Nat.cast_nonneg _) (s.resets_nn r)
    · have rebate := n.rebate M pad game fast low high b
      by_cases f : fast
      · exact Or.inr ⟨by simp [count,f],rebate⟩
      · exact Or.inl ⟨by simp [count,f],by simp [f]⟩
  · rw [haze_step]
    exact (g.we_step σ.tank_ge vol).trans (add_le_add err le_rfl)

variable (s σ)

/-- Iterate checkpoints along route. -/
theorem run (game : r.Threat E)
    (seed : s.Checkpoint σ 0 0 0 s.base σ.first)
    (p : r.Route σ.first c i j k)
    (hi : i ≤ σ.units) (hj : j ≤ σ.units) (hk : k ≤ P.s.l^2) :
    ∃ x, s.Checkpoint σ i j k x c := by
  induction p with
  | nil => exact ⟨_,seed⟩
  | @step i j k fast m pos one carry p ih =>
    have li : i ≤ σ.units := (Nat.le_add_right ..).trans hi
    have lj : j ≤ σ.units := (Nat.le_add_right ..).trans hj
    obtain ⟨x,h⟩ := ih li lj ((Nat.le_add_right ..).trans hk)
    have le : m ≤ σ.units := by cases fast <;> simp at * <;> omega
    exact h.step game fast m carry one pos le li hk (range_of_route p li lj)
      (range_of_route (.step fast m pos one carry p) hi hj)

end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
