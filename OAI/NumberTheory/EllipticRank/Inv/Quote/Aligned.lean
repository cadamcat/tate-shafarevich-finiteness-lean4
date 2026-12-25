-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Inv.API.Sums

public import OAI.NumberTheory.EllipticRank.Inv.Lock.Seal
public import OAI.NumberTheory.EllipticRank.Inv.Quote.Mapped

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Seal
variable {s : Seal W B} {x : State W}

/-- Agrees on Small cold contexts with the wallet through the mask. -/
def Aligned (s : Seal W B) (x : State W) (p : P.Table) : Prop :=
  ∀ (A : P.QueryBlock), B.Small A.slots → p.cost none A = x.value s.mask A

namespace Aligned

variable {p : P.Table} (e : s.Aligned x p) (n : s.Near x)
variable {α K I : Shape P.g}
include e

theorem diff (a b : Bundle P.C.tokens α) (h : B.Small (a.slots.prod b.slots)) :
    p.diff a b = x.w.q.diff (s.mask.portfolio a) (s.mask.portfolio b) :=
  (e (a.diff b) (by rwa [Bundle.slots_diff])).trans (x.sound.cold_same (s.mask.map_diff ..))

theorem proj (a : Bundle P.C.tokens (K.prod I)) (h : B.Small a.slots) :
    p.proj a = x.w.q.proj (s.mask.portfolio a) :=
  e (a.proj 0 1) h

theorem minusK (a : Bundle P.C.tokens (K.prod I)) (b : Bundle P.C.tokens K)
    (h : B.Small (a.slots.prod b.slots)) :
    p.minusK a b = x.w.q.minusK (s.mask.portfolio a) (s.mask.portfolio b) :=
  (e (a.minusK b) (by rwa [Bundle.slots_minusK])).trans (x.sound.cold_same (s.mask.map_minusK ..))

theorem minusI (a : Bundle P.C.tokens I) (b : Bundle P.C.tokens (K.prod I))
    (h : B.Small (a.slots.prod b.slots)) :
    p.minusI a b = x.w.q.minusI (s.mask.portfolio a) (s.mask.portfolio b) :=
  (e (a.minusI b) (by rwa [Bundle.slots_minusI])).trans (x.sound.cold_same (s.mask.map_minusI ..))

theorem ask (d : Coupon P.C P.roll) (a : Bundle P.C.tokens d.src)
    (h : B.Small (a.slots.prod (d.noise.slots.map P.C.offer.slot))) :
    d.ask P.C.offer p a = d.ask P.supply x.w.q (s.mask.portfolio a) := by
  rw [Coupon.ask_eq,Coupon.ask_eq]
  exact Finset.expect_congr rfl (fun t _ => (e (d.saw P.C.offer a t) (by rwa [Coupon.slots_saw])).trans
    (x.sound.cold_same (s.mask.map_saw d a t)))

theorem rate (u : P.C.tokens.Slot) (h : u.All B.Visible) :
    p.rate u = x.w.q.rate (s.mask.play.slot u) := by
  have l := e ((Ctx.single _ u).tap 1 id) (Cabinet.small_single h)
  cases u <;> exact l

theorem rkey {t} (h : B.Visible t) :
    p.rkey t = x.w.q.rkey (s.mask.port t) :=
  e.rate (.key t) h

/-- Near-additivity on cold joint tickets by stabilization and peeling. -/
theorem joint {j} (hj : j ∈ B.joints) (cold : j.v = none) (n : s.Near x) :
    j.Adds p := by
  have b := j.size
  cases j; cases cold
  rename_i list _ _ _ _
  have a i : list.slot i ∈ B.atoms none := B.joint_atom hj i
  change list.size ≤ _ at b
  change |p.cost none (.pi list.slot) - ∑ i, p.cost none (list.slot i)| ≤ _
  rw [e _ (B.small hj),Finset.sum_congr rfl (fun i _ => e _ (B.atom (a i)).toSmall)]
  exact (n.atoms a (show list.size ≤ _ by (set_option backward.isDefEq.respectTransparency false in
                                           let q2 := Scale.T P.s ^ 150
                                           let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                           have q4 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast (SlotList.size list))
                                           have q5 := @RankCircuits.Cash.Rules.castNatPow ℝ q3 (Scale.T P.s) 150
                                           have q6 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                                           let q7 : ℝ := Nat.cast (Scale.T P.s)
                                           have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 1 1 q6) rfl
                                           have q9 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q8
                                           have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 2 2 q6) rfl
                                           have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 4 4 q6) rfl
                                           have q12 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q9 q10) q11
                                           have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 8 1 q6) rfl
                                           have q14 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q12 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q7) q13
                                           have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 9 9 q6) rfl
                                           have q16 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q14 q15
                                           have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 18 18 q6) rfl
                                           have q18 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q16 q17
                                           have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 36 1 q6) rfl
                                           have q20 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q18 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q7) q19
                                           have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 37 37 q6) rfl
                                           have q22 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q20 q21
                                           have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 74 1 q6) rfl
                                           have q24 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q22 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q7) q23
                                           have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 75 75 q6) rfl
                                           have q26 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q24 q25
                                           have q27 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ (Eq.trans q5 q26) (@RankCircuits.Cash.Proof.normOne ℝ q3) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                           have q28 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           let q29 := RankCircuits.Cash.Proof.pre q7 150 RankCircuits.Cash.Proof.eps
                                           have q30 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q31 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                                           have q32 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q28 q30 q31
                                           have q33 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q2) RankCircuits.Cash.Proof.eps) _ _ q27 q32
                                           have q34 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q4 q33 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                           have q36 := @RankCircuits.Cash.Proof.sendCmp ℝ q3 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (SlotList.size list) P.s.M b
                                           have q37 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast P.s.M)
                                           have q38 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size list)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           let q39 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast P.s.M) 1 RankCircuits.Cash.Proof.eps
                                           have q40 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q39) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast
                                             (SlotList.size list)) 1 RankCircuits.Cash.Proof.eps))
                                           have q41 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q37 (RankCircuits.Cash.Proof.normNeg _ _ _ q4 q38) q40
                                           have q43 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                           have q44 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q43
                                           have q45 := Grains.Proof.lower _ _ _ q44 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                           have q46 := Grains.Proof.lower _ _ _ q45 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                           have q47 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                           have q48 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                           have q49 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q46 q47) (Grains.Proof.head _ _ _ _ q48)
                                           have q50 := Grains.Proof.step _ _ _ q49 (@Grains.Proof.head _ q7 1000000 _ (@Grains.Proof.tail _ _ 64 _ q48)) 0 150 _ 150 _ _ (Grains.Proof.nil q7) rfl
                                           have q51 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q46 q47) (Grains.Proof.head _ _ _ _ q48) 1 0 _ 149999999 RankCircuits.Cash.Proof.eps q29 q50 rfl
                                           have q52 := Grains.Proof.step _ _ _ q46 q47 0 0 _ 9599999936 q39 q29 q51 rfl
                                           have q53 := Grains.Proof.step _ _ _ q45 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                             (Scale.grain P.s))))) 0 0 _ 307199997952 q39 q29 q52 rfl
                                           have q54 := Grains.Proof.step _ _ _ q44 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 9830399934464 q39 q29 q53 rfl
                                           have q55 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 9830399934464 q39 q29 q54 rfl
                                           let q56 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q29
                                           have q57 := Grains.Proof.repay 1000000 9830399934464 13 q39 q29 (RankCircuits.Cash.Proof.node q56 (RankCircuits.Cash.Proof.leaf
                                             ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q39)) (Grains.Proof.b_one 1000000 rfl) q55 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                           have q58 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                           have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                             (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q29) rfl
                                           have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                             (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q39) rfl
                                           let q61 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q39
                                           have q62 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q29) q61
                                           have q63 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q59 q60 q62
                                           have q64 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q57 q58 q63
                                           have q65 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                           have q66 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q64 q65 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q61 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                             (@RankCircuits.Cash.Proof.aj ℝ _ _ q61))
                                           have q67 := Grains.Proof.lower _ _ _ q49 (@Grains.Proof.head _ q7 1000000 _ (@Grains.Proof.tail _ _ 64 _ q48))
                                           have q68 := Grains.Proof.pre_pos _ 150 _ q67 Grains.Proof.eps_pos
                                           have q69 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q68 rfl
                                           have q70 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q56
                                           have q71 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q29 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                             (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                           have q72 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q56) q61
                                           have q73 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q71 q70) q72
                                           have q74 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q66 q69 q73
                                           have q76 := fun (q1 : ¬SlotList.size list ≤ q2) => have q35 := (@RankCircuits.Cash.Proof.sendGap ℝ q3 ℕ (RankCircuits.Cash.embeddingNat ℝ) q2 (SlotList.size list) rfl
                                             (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q42 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q34 q35)
                                             (RankCircuits.Cash.Proof.certify _ _ _ _ q41 q36) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q38 (@RankCircuits.Cash.Proof.azr ℝ _ _))
                                             (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q75 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q42 q74
                                             (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q61 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q56 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                             (@RankCircuits.Cash.Proof.cLeaf ℝ _ q29 _ _ rfl) q31) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q39 _ _ rfl) q31) :); (RankCircuits.Cash.Proof.hfalse q75 :)
                                           exact Classical.byContradiction q76))).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                                                             let q2 : ℝ := Nat.cast (Scale.T P.s)
                                                                                             let q3 := q2 ^ 400
                                                                                             let q4 : ℝ := Nat.cast P.s.M
                                                                                             let q5 := q4⁻¹
                                                                                             let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                             let q7 := RankCircuits.Cash.Proof.pre q3⁻¹ 1 RankCircuits.Cash.Proof.eps
                                                                                             have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q7) (@Eq.refl Bool true)
                                                                                             have q9 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) (@RankCircuits.Cash.Proof.normAtom ℝ q6 (q3⁻¹)) q8
                                                                                             have q10 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q6 1 q3) q9
                                                                                             let q11 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
                                                                                             have q12 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                             have q13 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q5) q12
                                                                                             have q14 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
                                                                                             have q15 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q10 q13 q14
                                                                                             have q17 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                                                             have q18 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q17
                                                                                             have q19 := Grains.Proof.lower _ _ _ q18 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                                                             have q20 := Grains.Proof.lower _ _ _ q19 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _
                                                                                               (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                                             have q21 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                                               (Scale.grain P.s)))))
                                                                                             have q22 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                                               (Scale.grain P.s)))))
                                                                                             have q23 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q20 q21) (Grains.Proof.head _ _ _ _ q22)
                                                                                             have q24 := Grains.Proof.lower _ _ _ q23 (@Grains.Proof.head q4 q2 1000000 _ (@Grains.Proof.tail _ q4 64 _ q22))
                                                                                             have q25 := Grains.Proof.pre_pos _ 400 _ q24 Grains.Proof.eps_pos
                                                                                             have q26 := RankCircuits.Cash.Proof.preR q2 _ _ _ 400 (@RankCircuits.Cash.Proof.epsR ℝ q6 q11)
                                                                                             have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q26 rfl
                                                                                             have q28 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q7 RankCircuits.Cash.Proof.eps q7 400 (@RankCircuits.Cash.Proof.epsR ℝ q6 q7)
                                                                                             have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 (@Eq.refl Bool true)
                                                                                             let q30 := RankCircuits.Cash.Proof.pre q2 400 q11
                                                                                             let q31 := RankCircuits.Cash.Proof.pre q2 400 q7
                                                                                             let q32 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q31
                                                                                             have q33 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q30) q32
                                                                                             have q34 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q27 q29 q33
                                                                                             have q36 := @RankCircuits.Cash.Proof.epsL ℝ q6 RankCircuits.Cash.Proof.eps
                                                                                             have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q36) rfl
                                                                                             have q38 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q37
                                                                                             have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 1 q36) rfl
                                                                                             have q40 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q38 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q39
                                                                                             have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 3 3 q36) rfl
                                                                                             have q42 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q40 q41
                                                                                             have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 6 6 q36) rfl
                                                                                             have q44 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q42 q43
                                                                                             have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 12 12 q36) rfl
                                                                                             have q46 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q44 q45
                                                                                             have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 24 1 q36) rfl
                                                                                             have q48 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q46 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q47
                                                                                             have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 25 25 q36) rfl
                                                                                             have q50 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q48 q49
                                                                                             have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 50 50 q36) rfl
                                                                                             have q52 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q50 q51
                                                                                             have q53 := RankCircuits.Cash.Proof.preB q2 _ _ _ 100 100 q36
                                                                                             have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q53 rfl
                                                                                             have q55 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q52 q54
                                                                                             have q56 := RankCircuits.Cash.Proof.preB q2 _ _ _ 200 200 q36
                                                                                             have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 rfl
                                                                                             have q58 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q55 q57
                                                                                             have q59 := RankCircuits.Cash.Proof.preL q2 _ _ _ 400 (@RankCircuits.Cash.Proof.epsL ℝ q6 q7)
                                                                                             have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q59 rfl
                                                                                             have q61 := @RankCircuits.Cash.Proof.ajs ℝ q6 q32 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                             let q62 := RankCircuits.Cash.Proof.pre q2 400 RankCircuits.Cash.Proof.eps
                                                                                             let q63 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q62
                                                                                             have q64 := Grains.Proof.invert q3 q63 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7) q32 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                                                               ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q32) q58 (@RankCircuits.Cash.Proof.normAtom ℝ q6 (q3⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q25 rfl) q60 q61
                                                                                             have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q36 rfl
                                                                                             have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q31) (@Eq.refl Bool true)
                                                                                             have q67 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                                                               ⟨0, 1, 0⟩ q31)
                                                                                             have q68 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q65 q66 q67
                                                                                             have q70 := Grains.Proof.pre_pos _ 1 _ q23 Grains.Proof.eps_pos
                                                                                             let q71 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
                                                                                             have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q71) rfl
                                                                                             have q73 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q30 RankCircuits.Cash.Proof.eps q30 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q30)
                                                                                             have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q73 (@Eq.refl Bool true)
                                                                                             let q75 := RankCircuits.Cash.Proof.pre q4 1 q30
                                                                                             have q76 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q71) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q75)
                                                                                             have q77 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q72 q74 q76
                                                                                             have q79 := RankCircuits.Cash.Proof.preL q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q11)
                                                                                             have q80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q79 rfl
                                                                                             have q81 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 1 q11))
                                                                                               (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                             have q82 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) (@RankCircuits.Cash.Proof.normAtom ℝ q6 q5) (Grains.Proof.pos
                                                                                               (⟨1, 0, 0⟩) _ q70 rfl) q80 q81
                                                                                             have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q62) rfl
                                                                                             have q84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q4 _ _ _ 1 q26) rfl
                                                                                             have q85 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q62) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q75)
                                                                                             have q86 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q83 q84 q85
                                                                                             have q88 := Grains.Proof.step _ _ _ q23 (@Grains.Proof.head q4 q2 1000000 _ (@Grains.Proof.tail _ q4 64 _ q22)) 0 400 _ 400 _ _
                                                                                               (Grains.Proof.nil q2) rfl
                                                                                             have q89 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q20 q21)
                                                                                               (Grains.Proof.head _ _ _ _ q22) 1 0 _ 399999999 RankCircuits.Cash.Proof.eps q62 q88 rfl
                                                                                             have q90 := Grains.Proof.step _ _ _ q20 q21 0 0 _ 25599999936 q71 q62 q89 rfl
                                                                                             have q91 := Grains.Proof.step _ _ _ q19 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _
                                                                                               (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 819199997952 q71 q62 q90 rfl
                                                                                             have q92 := Grains.Proof.step _ _ _ q18 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                                               (Scale.grain P.s)))) 0 0 _ 26214399934464 q71 q62 q91 rfl
                                                                                             have q93 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q17 0 0 _ 26214399934464 q71 q62 q92 rfl
                                                                                             have q94 := Grains.Proof.repay 1000000 26214399934464 13 q71 q62 (RankCircuits.Cash.Proof.node q63 (RankCircuits.Cash.Proof.leaf
                                                                                               ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q71)) (Grains.Proof.b_one 1000000 rfl) q93 rfl
                                                                                               (@RankCircuits.Cash.Proof.ajs ℝ _ _ q63)
                                                                                             have q95 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                                                             have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩)
                                                                                               (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                                               (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q62) rfl
                                                                                             have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                                                               (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q71) rfl
                                                                                             let q98 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q71
                                                                                             have q99 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf
                                                                                               ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q62) q98
                                                                                             have q100 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q96 q97 q99
                                                                                             have q101 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q94 q95 q100
                                                                                             have q102 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q25 rfl
                                                                                             have q103 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q62 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                                               (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                                               (⟨1, 0, 0⟩) rfl
                                                                                             have q104 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q103 (@RankCircuits.Cash.Proof.aj ℝ q6 q63 q98)
                                                                                             have q105 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q101 q102 q104
                                                                                             have q107 := fun (q1 : ¬1 / q3 ≤ q5) => have q16 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q15
                                                                                               (@RankCircuits.Cash.Proof.negLE ℝ _ _ q5 q1) :); have q35 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q16 (Grains.Proof.pos
                                                                                               (⟨1, 0, 0⟩) _ q25 rfl) q34 :); have q69 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q35
                                                                                               (RankCircuits.Cash.Proof.heqMul _ _ _ q64 q68) (@RankCircuits.Cash.Proof.both ℝ _ _ q32 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                                               (@RankCircuits.Cash.Proof.cLeaf ℝ _ q31 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) :);
                                                                                               have q78 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q69 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q70 rfl) q77 :);
                                                                                               have q87 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q78 (RankCircuits.Cash.Proof.heqMul _ _ _ q82 q86)
                                                                                               (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q75 _ _
                                                                                               (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                                                               have q106 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q87 q105
                                                                                               (@RankCircuits.Cash.Proof.both ℝ _ _ _ q63 q98 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q62 _ _ (@Eq.refl Bool true))
                                                                                               (@RankCircuits.Cash.Proof.cLeaf ℝ _ q71 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
                                                                                               (RankCircuits.Cash.Proof.hfalse q106 :)
                                                                                             exact Classical.byContradiction q107))

include n

theorem rate_err (u : P.C.tokens.Slot) (h : u.All B.Visible) :
    |p.rate u - wrate (s.mask.play.slot u)| ≤ 1 / (P.s.T : ℝ)^500 := by
  rw [e.rate u h]
  exact (x.sound.rate_range _ (n.ready.has (Cabinet.small_single h).fits
    (by rw [SlotList.size_single]; (set_option backward.isDefEq.respectTransparency false in
                                    let q2 : ℝ := Nat.cast (Scale.T P.s)
                                    let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                    have q4 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                                    have q5 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q4) rfl
                                    have q6 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q5
                                    have q7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q4) rfl
                                    have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 4 q4) rfl
                                    have q9 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q6 q7) q8
                                    have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 8 1 q4) rfl
                                    have q11 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q9 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q10
                                    have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 9 9 q4) rfl
                                    have q13 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q11 q12
                                    have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 18 18 q4) rfl
                                    have q15 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q13 q14
                                    have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 36 1 q4) rfl
                                    have q17 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q15 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q16
                                    have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 37 37 q4) rfl
                                    have q19 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q17 q18
                                    have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 74 1 q4) rfl
                                    have q21 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q19 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q20
                                    have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 75 75 q4) rfl
                                    have q23 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q21 q22
                                    have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 150 150 q4) rfl
                                    have q25 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q23 q24
                                    let q26 := RankCircuits.Cash.Proof.pre q2 300 RankCircuits.Cash.Proof.eps
                                    have q27 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q28 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 1) (RankCircuits.Cash.Proof.normNeg _ _ _ q25 q27) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q30 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                    have q31 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q30
                                    have q32 := Grains.Proof.lower _ _ _ q31 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                    have q33 := Grains.Proof.lower _ _ _ q32 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                    have q34 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                    have q35 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                    have q36 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q33 q34) (Grains.Proof.head _ _ _ _ q35)
                                    have q37 := Grains.Proof.step _ _ _ q36 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q35)) 0 300 _ 300 _ _ (Grains.Proof.nil q2) rfl
                                    have q38 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q33 q34) (Grains.Proof.head _ _ _ _ q35) 0 0 _ 300000000 RankCircuits.Cash.Proof.eps q26 q37 rfl
                                    have q39 := Grains.Proof.step _ _ _ q33 q34 0 0 _ 19200000000 RankCircuits.Cash.Proof.eps q26 q38 rfl
                                    have q40 := Grains.Proof.step _ _ _ q32 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                      (Scale.grain P.s))))) 0 0 _ 614400000000 RankCircuits.Cash.Proof.eps q26 q39 rfl
                                    have q41 := Grains.Proof.step _ _ _ q31 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 19660800000000 RankCircuits.Cash.Proof.eps q26 q40 rfl
                                    have q42 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _
                                      (@Scale.grain _))) 0 0 _ 19660800000000 RankCircuits.Cash.Proof.eps q26 q41 rfl
                                    let q43 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q26
                                    have q44 := Grains.Proof.repay 1000000 19660800000000 13 RankCircuits.Cash.Proof.eps q26 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                      ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q43) (Grains.Proof.b_one 1000000 rfl) q42 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q45 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                    have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                      (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) q4 rfl
                                    have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                      (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q26) rfl
                                    have q48 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                      ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q26)
                                    have q49 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q46 q47 q48
                                    have q50 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q44 q45 q49
                                    have q51 := Grains.Proof.lower _ _ _ q36 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q35))
                                    have q52 := Grains.Proof.pre_pos _ 300 _ q51 Grains.Proof.eps_pos
                                    have q53 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q52 rfl
                                    have q54 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q43
                                    have q55 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q26 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                      (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                    have q56 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q50 q53 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q55 q54)
                                    have q58 := fun (q1 : ¬Nat.cast 1 ≤ q2 ^ 300) => have q29 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q28 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                      have q57 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q29 q56 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q43 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                      (@RankCircuits.Cash.Proof.cLeaf ℝ _ q26 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q57 :)
                                    exact Classical.byContradiction q58)))).trans (n.ready.slot_err u h)

theorem fresh (a : P.C.Slot) :
    |p.rate (P.C.offer.slot a) - P.rate a| ≤ (P.s.M : ℝ)⁻¹ := by
  have b := e.rate_err n _ (B.visible_offer a)
  rw [s.mask.offer] at b
  cases a <;> exact b.trans (by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 : ℝ := Nat.cast (Scale.T P.s)
                                 let q3 := q2 ^ 500
                                 let q4 : ℝ := Nat.cast P.s.M
                                 let q5 := q4⁻¹
                                 let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                 let q7 := RankCircuits.Cash.Proof.pre q3⁻¹ 1 RankCircuits.Cash.Proof.eps
                                 have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q7) (@Eq.refl Bool true)
                                 have q9 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) (@RankCircuits.Cash.Proof.normAtom ℝ q6 (q3⁻¹)) q8
                                 have q10 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q6 1 q3) q9
                                 let q11 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
                                 have q12 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q13 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q5) q12
                                 have q14 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
                                 have q15 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q10 q13 q14
                                 have q17 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                 have q18 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q17
                                 have q19 := Grains.Proof.lower _ _ _ q18 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                 have q20 := Grains.Proof.lower _ _ _ q19 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                 have q21 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                 have q22 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                 have q23 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q20 q21) (Grains.Proof.head _ _ _ _ q22)
                                 have q24 := Grains.Proof.lower _ _ _ q23 (@Grains.Proof.head q4 q2 1000000 _ (@Grains.Proof.tail _ q4 64 _ q22))
                                 have q25 := Grains.Proof.pre_pos _ 500 _ q24 Grains.Proof.eps_pos
                                 have q26 := RankCircuits.Cash.Proof.preR q2 _ _ _ 500 (@RankCircuits.Cash.Proof.epsR ℝ q6 q11)
                                 have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q26 rfl
                                 have q28 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q7 RankCircuits.Cash.Proof.eps q7 500 (@RankCircuits.Cash.Proof.epsR ℝ q6 q7)
                                 have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 (@Eq.refl Bool true)
                                 let q30 := RankCircuits.Cash.Proof.pre q2 500 q11
                                 let q31 := RankCircuits.Cash.Proof.pre q2 500 q7
                                 let q32 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q31
                                 have q33 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q30) q32
                                 have q34 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q27 q29 q33
                                 have q36 := @RankCircuits.Cash.Proof.epsL ℝ q6 RankCircuits.Cash.Proof.eps
                                 have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q36) rfl
                                 have q38 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q37
                                 have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 1 q36) rfl
                                 have q40 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q38 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q39
                                 have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 3 3 q36) rfl
                                 have q42 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q40 q41
                                 have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 6 1 q36) rfl
                                 have q44 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q42 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q43
                                 have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 7 7 q36) rfl
                                 have q46 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q44 q45
                                 have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 14 1 q36) rfl
                                 have q48 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q46 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q47
                                 have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 15 15 q36) rfl
                                 have q50 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q48 q49
                                 have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 30 1 q36) rfl
                                 have q52 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q50 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q51
                                 have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 31 31 q36) rfl
                                 have q54 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q52 q53
                                 have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 62 62 q36) rfl
                                 have q56 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q54 q55
                                 have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 124 1 q36) rfl
                                 have q58 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q56 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q57
                                 have q59 := RankCircuits.Cash.Proof.preB q2 _ _ _ 125 125 q36
                                 have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q59 rfl
                                 have q61 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q58 q60
                                 have q62 := RankCircuits.Cash.Proof.preB q2 _ _ _ 250 250 q36
                                 have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q62 rfl
                                 have q64 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q61 q63
                                 have q65 := RankCircuits.Cash.Proof.preL q2 _ _ _ 500 (@RankCircuits.Cash.Proof.epsL ℝ q6 q7)
                                 have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q65 rfl
                                 have q67 := @RankCircuits.Cash.Proof.ajs ℝ q6 q32 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                 let q68 := RankCircuits.Cash.Proof.pre q2 500 RankCircuits.Cash.Proof.eps
                                 let q69 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q68
                                 have q70 := Grains.Proof.invert q3 q69 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7) q32 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q32) q64
                                   (@RankCircuits.Cash.Proof.normAtom ℝ q6 (q3⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q25 rfl) q66 q67
                                 have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q36 rfl
                                 have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q31) (@Eq.refl Bool true)
                                 have q73 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q31)
                                 have q74 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q71 q72 q73
                                 have q76 := Grains.Proof.pre_pos _ 1 _ q23 Grains.Proof.eps_pos
                                 let q77 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
                                 have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q77) rfl
                                 have q79 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q30 RankCircuits.Cash.Proof.eps q30 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q30)
                                 have q80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q79 (@Eq.refl Bool true)
                                 let q81 := RankCircuits.Cash.Proof.pre q4 1 q30
                                 have q82 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q77) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q81)
                                 have q83 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q78 q80 q82
                                 have q85 := RankCircuits.Cash.Proof.preL q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q11)
                                 have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q85 rfl
                                 have q87 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 1 q11)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                 have q88 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) (@RankCircuits.Cash.Proof.normAtom ℝ q6 q5) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q76 rfl) q86 q87
                                 have q89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q68) rfl
                                 have q90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q4 _ _ _ 1 q26) rfl
                                 have q91 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q68) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q81)
                                 have q92 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q89 q90 q91
                                 have q94 := Grains.Proof.step _ _ _ q23 (@Grains.Proof.head q4 q2 1000000 _ (@Grains.Proof.tail _ q4 64 _ q22)) 0 500 _ 500 _ _ (Grains.Proof.nil q2) rfl
                                 have q95 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q20 q21) (Grains.Proof.head _ _ _ _ q22) 1 0 _ 499999999 RankCircuits.Cash.Proof.eps q68 q94 rfl
                                 have q96 := Grains.Proof.step _ _ _ q20 q21 0 0 _ 31999999936 q77 q68 q95 rfl
                                 have q97 := Grains.Proof.step _ _ _ q19 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 1023999997952 q77 q68 q96 rfl
                                 have q98 := Grains.Proof.step _ _ _ q18 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 32767999934464 q77 q68 q97 rfl
                                 have q99 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q17 0 0 _ 32767999934464 q77 q68 q98 rfl
                                 have q100 := Grains.Proof.repay 1000000 32767999934464 13 q77 q68 (RankCircuits.Cash.Proof.node q69 (RankCircuits.Cash.Proof.leaf
                                   ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q77)) (Grains.Proof.b_one 1000000 rfl) q99 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ q69)
                                 have q101 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                 have q102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                   (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q68) rfl
                                 have q103 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                   (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q77) rfl
                                 let q104 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q77
                                 have q105 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q68) q104
                                 have q106 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q102 q103 q105
                                 have q107 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q100 q101 q106
                                 have q108 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q25 rfl
                                 have q109 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q68 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                   (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                 have q110 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q109 (@RankCircuits.Cash.Proof.aj ℝ q6 q69 q104)
                                 have q111 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q107 q108 q110
                                 have q113 := fun (q1 : ¬1 / q3 ≤ q5) => have q16 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q15 (@RankCircuits.Cash.Proof.negLE ℝ _ _ q5 q1) :);
                                   have q35 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q16 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q25 rfl) q34 :); have q75 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q35
                                   (RankCircuits.Cash.Proof.heqMul _ _ _ q70 q74) (@RankCircuits.Cash.Proof.both ℝ _ _ q32 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q31 _ _ (@Eq.refl Bool true))
                                   (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q84 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q75 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q76 rfl) q83 :);
                                   have q93 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q84 (RankCircuits.Cash.Proof.heqMul _ _ _ q88 q92) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
                                   (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q81 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                   have q112 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q93 q111 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q69 q104 _ _ _
                                   (@RankCircuits.Cash.Proof.cLeaf ℝ _ q68 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q77 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
                                   (RankCircuits.Cash.Proof.hfalse q112 :)
                                 exact Classical.byContradiction q113))

theorem tag_err {t} (h : B.Visible t) :
    |p.rkey t - (s.mask.tag t).rate| ≤ 1 / (P.s.T : ℝ)^500 :=
  e.rate_err n (.key t) h

/-- Summed key prices match portfolio rate up to small error. -/
theorem wr_err (a : Bundle P.C.tokens α) (h : B.Small a.slots) :
    |a.l.total p.rkey - wr (s.mask.portfolio a)| ≤ 1 / (P.s.T : ℝ)^400 :=
  (total_err (l := a.l) (g := fun t => (s.mask.tag t).rate)
    (fun i => e.tag_err n (h.fits i))).trans
      (by change (a.slots.size : ℝ) * _ ≤ _; (set_option backward.isDefEq.respectTransparency false in
                                              let q2 : ℝ := Nat.cast (SlotList.size (Bundle.slots a))
                                              let q3 : ℝ := Nat.cast (Scale.T P.s)
                                              let q4 := q3 ^ 500
                                              let q5 := q3 ^ 400
                                              let q6 := 1 / q5
                                              have q7 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                              have q8 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q7
                                              have q9 := Grains.Proof.lower _ _ _ q8 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                              have q10 := Grains.Proof.lower _ _ _ q9 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                              have q11 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                              have q12 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                              have q13 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q10 q11) (Grains.Proof.head _ _ _ _ q12)
                                              have q14 := Grains.Proof.lower _ _ _ q13 (@Grains.Proof.head _ q3 1000000 _ (@Grains.Proof.tail _ _ 64 _ q12))
                                              have q15 := Grains.Proof.pre_pos _ 400 _ q14 Grains.Proof.eps_pos
                                              let q16 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                              let q17 := RankCircuits.Cash.Proof.pre q4⁻¹ 1 RankCircuits.Cash.Proof.eps
                                              have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q16 q17) (@Eq.refl Bool true)
                                              have q19 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q16) (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q4⁻¹)) q18
                                              have q20 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q16 1 q4) q19
                                              have q21 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q16 q17)
                                              have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 (@Eq.refl Bool true)
                                              have q23 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q16 q2) q20 q22
                                              let q24 := RankCircuits.Cash.Proof.pre q5⁻¹ 1 RankCircuits.Cash.Proof.eps
                                              have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q16 q24) (@Eq.refl Bool true)
                                              have q26 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q16) (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q5⁻¹)) q25
                                              have q27 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q16 1 q5) q26
                                              have q28 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q29 := @RankCircuits.Cash.Proof.normNeg ℝ _ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q24) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q24) q27 q28
                                              have q30 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q23 q29 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                              have q32 := Grains.Proof.pre_pos _ 500 _ q14 Grains.Proof.eps_pos
                                              have q33 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q24 RankCircuits.Cash.Proof.eps q24 500 (@RankCircuits.Cash.Proof.epsR ℝ q16 q24)
                                              have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q33 (@Eq.refl Bool true)
                                              let q35 := RankCircuits.Cash.Proof.pre q2 1 q17
                                              have q36 := RankCircuits.Cash.Proof.preR q3 _ _ _ 500 (@RankCircuits.Cash.Proof.epsR ℝ q16 q35)
                                              have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 (@Eq.refl Bool true)
                                              let q38 := RankCircuits.Cash.Proof.pre q3 500 q35
                                              have q39 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 500 q24)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q38)
                                              have q40 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q34 q37 q39
                                              have q42 := @RankCircuits.Cash.Proof.epsL ℝ q16 RankCircuits.Cash.Proof.eps
                                              have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q42) rfl
                                              have q44 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)) q43
                                              have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 1 q42) rfl
                                              have q46 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q44 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q3) q45
                                              have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 3 3 q42) rfl
                                              have q48 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q46 q47
                                              have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 6 1 q42) rfl
                                              have q50 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q48 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q3) q49
                                              have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 7 7 q42) rfl
                                              have q52 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q50 q51
                                              have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 14 1 q42) rfl
                                              have q54 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q52 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q3) q53
                                              have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 15 15 q42) rfl
                                              have q56 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q54 q55
                                              have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 30 1 q42) rfl
                                              have q58 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q56 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q3) q57
                                              have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 31 31 q42) rfl
                                              have q60 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q58 q59
                                              have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 62 62 q42) rfl
                                              have q62 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q60 q61
                                              have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 124 1 q42) rfl
                                              have q64 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q62 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q3) q63
                                              have q65 := RankCircuits.Cash.Proof.preB q3 _ _ _ 125 125 q42
                                              have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q65 rfl
                                              have q67 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q64 q66
                                              have q68 := RankCircuits.Cash.Proof.preB q3 _ _ _ 250 250 q42
                                              have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q68 rfl
                                              have q70 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q67 q69
                                              have q71 := RankCircuits.Cash.Proof.preL q3 _ _ _ 500 (@RankCircuits.Cash.Proof.epsL ℝ q16 q17)
                                              have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q71 rfl
                                              have q73 := @RankCircuits.Cash.Proof.ajs ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 500 q17)) (RankCircuits.Cash.Proof.leaf
                                                ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                              have q74 := Grains.Proof.invert _ _ _ _ _ q70 (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q4⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q32 rfl) q72 q73
                                              have q75 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q17 RankCircuits.Cash.Proof.eps q17 1 (@RankCircuits.Cash.Proof.epsR ℝ q16 q17)
                                              let q76 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                                              have q77 := @RankCircuits.Cash.Proof.preL ℝ _ q3 q17 q76 q35 500 q75
                                              have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q77 (@Eq.refl Bool true)
                                              have q79 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q16 q76) (@Eq.refl Bool true)
                                              let q80 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q76
                                              have q81 := @RankCircuits.Cash.Proof.aj ℝ q16 q80 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q38)
                                              have q82 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q79 q78 q81
                                              have q84 := RankCircuits.Cash.Proof.preB q3 _ _ _ 500 400 (@RankCircuits.Cash.Proof.epsR ℝ q16 q24)
                                              have q85 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q84 rfl
                                              have q86 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q76 RankCircuits.Cash.Proof.eps q76 400 (@RankCircuits.Cash.Proof.epsR ℝ q16 q76)
                                              have q87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q86 (@Eq.refl Bool true)
                                              let q88 := RankCircuits.Cash.Proof.pre q3 900 q24
                                              let q89 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 400 q76)
                                              have q90 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q88) q89
                                              have q91 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q85 q87 q90
                                              have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 12 12 q42) rfl
                                              have q94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 6 6 q42) rfl
                                              have q95 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q48 q94
                                              have q96 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q95 q93
                                              have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 24 1 q42) rfl
                                              have q98 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q96 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q3) q97
                                              have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 25 25 q42) rfl
                                              have q100 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q98 q99
                                              have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 50 50 q42) rfl
                                              have q102 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q100 q101
                                              have q103 := RankCircuits.Cash.Proof.preB q3 _ _ _ 100 100 q42
                                              have q104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q103 rfl
                                              have q105 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q102 q104
                                              have q106 := RankCircuits.Cash.Proof.preB q3 _ _ _ 200 200 q42
                                              have q107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q106 rfl
                                              have q108 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q105 q107
                                              have q109 := RankCircuits.Cash.Proof.preL q3 _ _ _ 400 (@RankCircuits.Cash.Proof.epsL ℝ q16 q24)
                                              have q110 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q109 rfl
                                              have q111 := @RankCircuits.Cash.Proof.ajs ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 400 q24)) (RankCircuits.Cash.Proof.leaf
                                                ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                              have q112 := Grains.Proof.invert _ _ _ _ _ q108 (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q5⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q15 rfl) q110 q111
                                              have q113 := @RankCircuits.Cash.Proof.epsL ℝ q16 (RankCircuits.Cash.Proof.pre q3 500 RankCircuits.Cash.Proof.eps)
                                              have q114 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q113 rfl
                                              have q115 := RankCircuits.Cash.Proof.preB q3 _ _ _ 400 500 (@RankCircuits.Cash.Proof.epsR ℝ q16 q24)
                                              have q116 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q115 rfl
                                              let q117 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 500 RankCircuits.Cash.Proof.eps)
                                              have q118 := @RankCircuits.Cash.Proof.aj ℝ q16 q117 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q88)
                                              have q119 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q114 q116 q118
                                              have q121 := RankCircuits.Cash.Proof.preB q3 _ _ _ 400 100 q42
                                              have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q121 rfl
                                              have q123 := RankCircuits.Cash.Proof.preL q3 _ _ _ 400 (@RankCircuits.Cash.Proof.epsL ℝ q16 q76)
                                              have q124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q123 rfl
                                              have q125 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q122 q124 (@RankCircuits.Cash.Proof.aj ℝ q16 q117 q89)
                                              have q127 := @RankCircuits.Cash.Rules.castNatPow ℝ q16 P.s.M 5
                                              let q128 : ℝ := Nat.cast P.s.M
                                              have q129 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q128 _ _ _ 2 2 q42) rfl
                                              have q130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q128 _ _ _ 1 1 q42) rfl
                                              have q131 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q128 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q128)) q130
                                              have q132 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q131 q129
                                              have q133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q128 _ _ _ 4 1 q42) rfl
                                              have q134 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q132 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q128) q133
                                              have q135 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q76 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              let q136 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q76
                                              have q137 := @RankCircuits.Cash.Proof.normNeg ℝ _ q2 q80 q136 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q2) q135
                                              let q138 := RankCircuits.Cash.Proof.pre q128 5 RankCircuits.Cash.Proof.eps
                                              have q139 := @RankCircuits.Cash.Proof.ajs ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q138) q136
                                              have q140 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q127 q134) q137 q139
                                              have q141 := @RankCircuits.Cash.Proof.sendCmp ℝ q16 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (SlotList.size (Bundle.slots a)) (P.s.M ^ 5) (Cabinet.Small.size h)
                                              have q142 := RankCircuits.Cash.Proof.certify _ _ _ _ q140 q141
                                              have q144 := Grains.Proof.step _ _ _ q13 (@Grains.Proof.head q128 q3 1000000 _ (@Grains.Proof.tail _ q128 64 _ q12)) 0 100 _ 100 _ _ (Grains.Proof.nil q3) rfl
                                              let q145 := RankCircuits.Cash.Proof.pre q3 100 RankCircuits.Cash.Proof.eps
                                              have q146 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q10 q11) (Grains.Proof.head _ _ _ _ q12) 5 0 _ 99999995 RankCircuits.Cash.Proof.eps q145 q144 rfl
                                              have q147 := Grains.Proof.step _ _ _ q10 q11 0 0 _ 6399999680 q138 q145 q146 rfl
                                              have q148 := Grains.Proof.step _ _ _ q9 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                (Scale.grain P.s))))) 0 0 _ 204799989760 q138 q145 q147 rfl
                                              have q149 := Grains.Proof.step _ _ _ q8 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 6553599672320 q138 q145 q148 rfl
                                              have q150 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q7 0 0 _ 6553599672320 q138 q145 q149 rfl
                                              let q151 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q145
                                              have q152 := Grains.Proof.repay 1000000 6553599672320 13 q138 q145 (RankCircuits.Cash.Proof.node q151 (RankCircuits.Cash.Proof.leaf
                                                ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q138)) (Grains.Proof.b_one 1000000 rfl) q150 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                              have q153 := @RankCircuits.Cash.Proof.hpos ℝ q16 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                              have q154 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q16 q145) rfl
                                              have q155 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q16 q138) rfl
                                              let q156 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q138
                                              have q157 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q145) q156
                                              have q158 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q154 q155 q157
                                              have q159 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q152 q153 q158
                                              have q160 := Grains.Proof.pre_pos _ 100 _ q14 Grains.Proof.eps_pos
                                              have q161 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q160 rfl
                                              have q162 := @RankCircuits.Cash.Proof.aLeaf ℝ q16 q145 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                              have q163 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q162 (@RankCircuits.Cash.Proof.aj ℝ q16 q151 q156)
                                              have q164 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q159 q161 q163
                                              have q166 := fun (q1 : ¬q2 * (1 / q4) ≤ q6) => have q31 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q30 (@RankCircuits.Cash.Proof.negLE ℝ _ _ q6 q1) :);
                                                have q41 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q31 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q32 rfl) q40 :); have q83 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q41
                                                (RankCircuits.Cash.Proof.heqMul _ _ _ q74 q82) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ q80 _ (@RankCircuits.Cash.Proof.right1 ℝ _ q80 _ _ _ q80 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q38 _ _
                                                (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q80)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q80)) :); have q92 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q83
                                                (Grains.Proof.pos (⟨1, 0, 0⟩) _ q15 rfl) q91 :); have q120 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q92 (RankCircuits.Cash.Proof.heqMul _ _ _ q112 q119)
                                                (@RankCircuits.Cash.Proof.left0 ℝ _ _ q89 _ q117 _ (@RankCircuits.Cash.Proof.right1 ℝ _ q117 _ _ _ q117 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q88 _ _ (@Eq.refl Bool true))
                                                (@RankCircuits.Cash.Proof.azr ℝ _ q117)) (@RankCircuits.Cash.Proof.aj ℝ _ q117 q89)) :); have q126 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos
                                                (⟨1, 0, 0⟩) _ q15 rfl) q120 q125 :); have q143 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q126 q142 (@RankCircuits.Cash.Proof.left1 ℝ _ _ q80 _ _ _
                                                (@RankCircuits.Cash.Proof.right0 ℝ _ q136 _ q80 _ _ q135 (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                have q165 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q143 q164 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q151 q156 _ _ _
                                                (@RankCircuits.Cash.Proof.cLeaf ℝ _ q145 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q138 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
                                                (RankCircuits.Cash.Proof.hfalse q165 :)
                                              exact Classical.byContradiction q166))

theorem cap {t} (h : B.Visible t) : p.rkey t ≤ t.shape.vol := by
  rw [e.rkey h]; exact n.ready.cap h

set_option maxHeartbeats 4000000 in
theorem diag {t} (h : B.Visible t) :
    p.diff (.single P.C.tokens t) (.single P.C.tokens t) ≤ p.rkey t + P.s.slack t.shape.vol := by
  have g := (Cabinet.small_key h).fits
  rw [e.diff (.single P.C.tokens t) (.single P.C.tokens t)
    ⟨by simp only [_root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_eq, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.card_bag, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.port_seed, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.l_wrap, _root_.OAI.NumberTheory.EllipticRank.Inv.Coupon.slots_saw, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Stamp.l_one, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_mk, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_pi, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_read, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Fork.l_input, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusI, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Rename.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.l_portfolio, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_turn, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusK, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_diff, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Tape.slots_block, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_copies, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_noop, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_key, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_tap, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_fuse, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_c, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_ofBag, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_aux, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_proj, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_pi]; 
                               (set_option backward.isDefEq.respectTransparency false in
                                let q2 := P.s.M ^ 5
                                let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                have q4 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                have q5 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 1) (@RankCircuits.Cash.Proof.normNat ℝ q3 1) q4
                                have q6 := Eq.trans (@RankCircuits.Cash.Rules.castNatAdd ℝ q3 1 1) q5
                                have q7 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                                let q8 : ℝ := Nat.cast P.s.M
                                have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 1 1 q7) rfl
                                have q10 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q9
                                have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 2 2 q7) rfl
                                have q12 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q10 q11
                                have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 4 1 q7) rfl
                                have q14 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q12 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q8) q13
                                have q15 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q3 P.s.M 5) q14
                                have q16 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q15 (@RankCircuits.Cash.Proof.normOne ℝ q3) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                have q17 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                let q18 := RankCircuits.Cash.Proof.pre q8 5 RankCircuits.Cash.Proof.eps
                                have q19 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q20 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                                have q21 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q17 q19 q20
                                have q22 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q2) RankCircuits.Cash.Proof.eps) _ _ q16 q21
                                have q23 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q24 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q18)
                                have q25 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q6 q22 (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q23 q24)
                                have q27 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                have q28 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q27
                                have q29 := Grains.Proof.lower _ _ _ q28 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                have q30 := Grains.Proof.lower _ _ _ q29 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                have q31 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                have q32 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                have q33 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q30 q31) (Grains.Proof.head _ _ _ _ q32) 0 5 _ 5 _ _ (Grains.Proof.nil q8) rfl
                                have q34 := Grains.Proof.step _ _ _ q30 q31 0 0 _ 320 RankCircuits.Cash.Proof.eps q18 q33 rfl
                                have q35 := Grains.Proof.step _ _ _ q29 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                  (Scale.grain P.s))))) 0 0 _ 10240 RankCircuits.Cash.Proof.eps q18 q34 rfl
                                have q36 := Grains.Proof.step _ _ _ q28 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 327680 RankCircuits.Cash.Proof.eps q18 q35 rfl
                                have q37 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 327680 RankCircuits.Cash.Proof.eps q18 q36 rfl
                                let q38 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q18
                                have q39 := Grains.Proof.repay 1000000 327680 13 RankCircuits.Cash.Proof.eps q18 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                  ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q38) (Grains.Proof.b_one 1000000 rfl) q37 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                have q40 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                  (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) q7 rfl
                                have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                  (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q18) rfl
                                have q43 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                  ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q18)
                                have q44 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q41 q42 q43
                                have q45 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q39 q40 q44
                                have q46 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q30 q31) (Grains.Proof.head _ _ _ _ q32)
                                have q47 := Grains.Proof.pre_pos _ 5 _ q46 Grains.Proof.eps_pos
                                have q48 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q47 rfl
                                have q49 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q38
                                have q50 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q18 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                  (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                have q51 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q45 q48 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q50 q49)
                                have q53 := fun (q1 : ¬1 + 1 ≤ q2) => have q26 := (@RankCircuits.Cash.Proof.sendGap ℝ q3 ℕ (RankCircuits.Cash.embeddingNat ℝ) q2 (1 + 1) rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                  have q52 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q25 q26) q51 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q38 _ _ _ q17
                                  (@RankCircuits.Cash.Proof.cLeaf ℝ _ q18 _ _ rfl) q20) :); (RankCircuits.Cash.Proof.hfalse q52 :)
                                exact Classical.byContradiction q53), by simpa only [_root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_eq, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.card_bag, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.port_seed, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.l_wrap, _root_.OAI.NumberTheory.EllipticRank.Inv.Coupon.slots_saw, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Stamp.l_one, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_mk, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_pi, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_read, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Fork.l_input, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusI, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Rename.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.l_portfolio, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_turn, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusK, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_diff, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Tape.slots_block, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_copies, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_noop, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_key, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_tap, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_fuse, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_c, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_ofBag, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_aux, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_proj, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_pi] using g.prod g⟩]
  exact (n.ready.diag h).trans (by (set_option backward.isDefEq.respectTransparency false in
                                    let q2 := (s.mask.tag t).rate
                                    let q3 := Shape.vol (Catalog.Tok.shape t)
                                    let q4 : ℝ := Nat.cast P.s.G
                                    let q5 := q4 ^ 60
                                    let q6 : ℝ := Nat.cast (Scale.T P.s)
                                    let q7 := q6 ^ 400
                                    have q8 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                    have q9 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q8
                                    have q10 := Grains.Proof.lower _ _ _ q9 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                    have q11 := Grains.Proof.lower _ _ _ q10 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                    have q12 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                    have q13 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                    have q14 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q11 q12) (Grains.Proof.head _ _ _ _ q13)
                                    have q15 := Grains.Proof.lower _ _ _ q14 (@Grains.Proof.head _ q6 1000000 _ (@Grains.Proof.tail q4 _ 64 _ q13))
                                    have q16 := Grains.Proof.pre_pos _ 400 _ q15 Grains.Proof.eps_pos
                                    have q17 := Grains.Proof.pre_pos _ 60 _ (Grains.Proof.lower _ _ _ q11 q12) Grains.Proof.eps_pos
                                    let q18 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                    have q19 := @RankCircuits.Cash.Proof.certify _ q18 RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)
                                      (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@Shape.vol_nonneg P.g
                                      (Catalog.Tok.shape t))
                                    have q20 := Grains.Proof.step _ _ _ q14 (@Grains.Proof.head _ q6 1000000 _ (@Grains.Proof.tail q4 _ 64 _ q13)) 400 400 _ 0 _ _ (Grains.Proof.nil q6) rfl
                                    let q21 := RankCircuits.Cash.Proof.pre q6 400 RankCircuits.Cash.Proof.eps
                                    have q22 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q11 q12) (Grains.Proof.head _ _ _ _ q13) 1 1 _ 0 q21 q21 q20 rfl
                                    let q23 : ℝ := Nat.cast P.s.M
                                    let q24 := RankCircuits.Cash.Proof.pre q23 1 q21
                                    have q25 := Grains.Proof.step _ _ _ q11 q12 0 59 _ 59 q24 q24 q22 rfl
                                    let q26 := RankCircuits.Cash.Proof.pre q4 59 q24
                                    have q27 := Grains.Proof.step _ _ _ q10 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 1888 q24 q26 q25 rfl
                                    have q28 := Grains.Proof.step _ _ _ q9 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 60416 q24 q26 q27 rfl
                                    have q29 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q8 0 0 _ 60416 q24 q26 q28 rfl
                                    let q30 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q26
                                    have q31 := Grains.Proof.repay 1000000 60416 13 q24 q26 (RankCircuits.Cash.Proof.node q30 (RankCircuits.Cash.Proof.leaf
                                      ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q24)) (Grains.Proof.b_one 1000000 rfl) q29 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                    have q32 := @RankCircuits.Cash.Proof.hpos ℝ q18 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                    have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                      (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q18 q26) rfl
                                    have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                      (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q18 q24) rfl
                                    let q35 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q24
                                    have q36 := @RankCircuits.Cash.Proof.aj ℝ q18 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q26) q35
                                    have q37 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q33 q34 q36
                                    have q38 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q31 q32 q37
                                    have q39 := Grains.Proof.pre_pos _ 59 _ (Grains.Proof.lower _ _ _ q11 q12) (Grains.Proof.pre_pos _ 1 _ q14 q16)
                                    have q40 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q39 rfl
                                    have q41 := @RankCircuits.Cash.Proof.aLeaf ℝ q18 q26 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                      (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                    have q42 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q41 (@RankCircuits.Cash.Proof.aj ℝ q18 q30 q35)
                                    have q43 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q38 q40 q42
                                    let q44 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
                                    have q45 := RankCircuits.Cash.Proof.preR q6 _ _ _ 400 (@RankCircuits.Cash.Proof.epsR ℝ q18 q44)
                                    have q46 := RankCircuits.Cash.Proof.preR q4 _ _ _ 59 (RankCircuits.Cash.Proof.preR q23 _ _ _ 1 q45)
                                    have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q46 rfl
                                    have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q23 _ _ _ 1 q45) rfl
                                    let q49 := RankCircuits.Cash.Proof.pre q6 400 q44
                                    let q50 := RankCircuits.Cash.Proof.pre q23 1 q49
                                    let q51 := RankCircuits.Cash.Proof.pre q4 59 q50
                                    have q52 := @RankCircuits.Cash.Proof.aj ℝ q18 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q51) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q50)
                                    have q53 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q47 q48 q52
                                    have q54 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q19 q43 q53
                                    have q55 := Grains.Proof.pre_pos _ 1 _ (Grains.Proof.lower _ _ _ q11 q12) Grains.Proof.eps_pos
                                    let q56 := RankCircuits.Cash.Proof.pre q5⁻¹ 1 RankCircuits.Cash.Proof.eps
                                    have q57 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q18 q56)
                                    have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 (@Eq.refl Bool true)
                                    have q59 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q18 q3) (@RankCircuits.Cash.Proof.normAtom ℝ q18 (q5⁻¹)) q58
                                    have q60 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q18 q3 q5) q59
                                    have q61 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q18 q2) q60 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                    let q62 := RankCircuits.Cash.Proof.pre q7⁻¹ 1 RankCircuits.Cash.Proof.eps
                                    have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q18 q62) (@Eq.refl Bool true)
                                    have q64 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q18) (@RankCircuits.Cash.Proof.normAtom ℝ q18 (q7⁻¹)) q63
                                    have q65 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q18 1 q7) q64
                                    have q66 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q61 q65 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                    have q67 := @RankCircuits.Cash.Proof.normAtom ℝ q18 (Db.rkey p t)
                                    let q68 := RankCircuits.Cash.Proof.pre q4⁻¹ 1 RankCircuits.Cash.Proof.eps
                                    have q69 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q18 q68)
                                    have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q69 rfl
                                    have q71 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q18 q3) (@RankCircuits.Cash.Proof.normAtom ℝ q18 (q4⁻¹)) q70
                                    have q72 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q18 q3 q4) q71
                                    have q73 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q18 (q23⁻¹)) q72 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q74 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q67 q73 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    let q75 := RankCircuits.Cash.Proof.pre (Db.rkey p t) 1 RankCircuits.Cash.Proof.eps
                                    have q76 := @RankCircuits.Cash.Proof.cLeaf ℝ q18 q75 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q77 := @RankCircuits.Cash.Proof.azl ℝ q18 RankCircuits.Cash.Proof.z
                                    let q78 := RankCircuits.Cash.Proof.pre q23⁻¹ 1 RankCircuits.Cash.Proof.eps
                                    have q79 := @RankCircuits.Cash.Proof.cLeaf ℝ q18 q78 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    let q80 := RankCircuits.Cash.Proof.pre q3 1 q68
                                    have q81 := @RankCircuits.Cash.Proof.cLeaf ℝ q18 q80 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q82 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q79 q81 q77
                                    have q83 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q76 q82 q77
                                    have q84 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q66 (RankCircuits.Cash.Proof.normNeg _ _ _ q74 q83) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                                      (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                    let q86 := RankCircuits.Cash.Proof.pre q3 1 q56
                                    have q87 := RankCircuits.Cash.Proof.preR q6 _ _ _ 400 (@RankCircuits.Cash.Proof.epsR ℝ q18 q86)
                                    have q88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q87 (@Eq.refl Bool true)
                                    have q89 := RankCircuits.Cash.Proof.preR q6 _ _ _ 400 (@RankCircuits.Cash.Proof.epsR ℝ q18 q75)
                                    have q90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q89 rfl
                                    let q91 := RankCircuits.Cash.Proof.pre q6 400 q86
                                    let q92 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q91
                                    let q93 := RankCircuits.Cash.Proof.pre q6 400 q75
                                    let q94 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q93
                                    have q95 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q88 q90 (@RankCircuits.Cash.Proof.ajs ℝ q18 q92 q94)
                                    have q96 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q62 RankCircuits.Cash.Proof.eps q62 400 (@RankCircuits.Cash.Proof.epsR ℝ q18 q62)
                                    have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q96 (@Eq.refl Bool true)
                                    let q98 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                                    have q99 := RankCircuits.Cash.Proof.preR q6 _ _ _ 400 (@RankCircuits.Cash.Proof.epsR ℝ q18 q98)
                                    have q100 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q99 rfl
                                    let q101 := RankCircuits.Cash.Proof.pre q6 400 q62
                                    let q102 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q101
                                    let q103 := RankCircuits.Cash.Proof.pre q6 400 q98
                                    let q104 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q103
                                    have q105 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q97 q100 (@RankCircuits.Cash.Proof.aj ℝ q18 q102 q104)
                                    have q106 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q95 q105 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q107 := RankCircuits.Cash.Proof.preR q6 _ _ _ 400 (@RankCircuits.Cash.Proof.epsR ℝ q18 q78)
                                    have q108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q107 rfl
                                    have q109 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q80 RankCircuits.Cash.Proof.eps q80 400 (@RankCircuits.Cash.Proof.epsR ℝ q18 q80)
                                    have q110 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q109 (@Eq.refl Bool true)
                                    let q111 := RankCircuits.Cash.Proof.pre q6 400 q78
                                    let q112 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q111
                                    let q113 := RankCircuits.Cash.Proof.pre q6 400 q80
                                    let q114 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q113
                                    have q115 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q108 q110 (@RankCircuits.Cash.Proof.aj ℝ q18 q112 q114)
                                    have q116 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q106 q115 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q118 := @RankCircuits.Cash.Proof.epsL ℝ q18 RankCircuits.Cash.Proof.eps
                                    have q119 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 1 1 q118) rfl
                                    have q120 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q6 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q6)) q119
                                    have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 2 1 q118) rfl
                                    have q122 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q120 (@RankCircuits.Cash.Proof.normAtom ℝ q18 q6) q121
                                    have q123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 3 3 q118) rfl
                                    have q124 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q122 q123
                                    have q125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 6 6 q118) rfl
                                    have q126 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q124 q125
                                    have q127 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 12 12 q118) rfl
                                    have q128 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q126 q127
                                    have q129 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 24 1 q118) rfl
                                    have q130 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q128 (@RankCircuits.Cash.Proof.normAtom ℝ q18 q6) q129
                                    have q131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 25 25 q118) rfl
                                    have q132 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q130 q131
                                    have q133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 50 50 q118) rfl
                                    have q134 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q132 q133
                                    have q135 := RankCircuits.Cash.Proof.preB q6 _ _ _ 100 100 q118
                                    have q136 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q135 rfl
                                    have q137 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q134 q136
                                    have q138 := RankCircuits.Cash.Proof.preB q6 _ _ _ 200 200 q118
                                    have q139 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q138 rfl
                                    have q140 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q137 q139
                                    have q141 := RankCircuits.Cash.Proof.preL q6 _ _ _ 400 (@RankCircuits.Cash.Proof.epsL ℝ q18 q62)
                                    have q142 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q141 rfl
                                    have q143 := @RankCircuits.Cash.Proof.ajs ℝ q18 q102 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                    have q144 := Grains.Proof.invert q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q21) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q62) q102 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                      ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q102) q140 (@RankCircuits.Cash.Proof.normAtom ℝ q18 (q7⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q16 rfl) q142 q143
                                    have q145 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q118 rfl
                                    have q146 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q18 q101) (@Eq.refl Bool true)
                                    let q147 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q101
                                    have q148 := @RankCircuits.Cash.Proof.aj ℝ q18 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q147
                                    have q149 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q145 q146 q148
                                    have q150 := @RankCircuits.Cash.Proof.cLeaf ℝ q18 q101 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q151 := @RankCircuits.Cash.Proof.left0 ℝ _ q102 q104 q147 RankCircuits.Cash.Proof.z q104 q150 (@RankCircuits.Cash.Proof.azl ℝ q18 q104)
                                    let q152 := RankCircuits.Cash.Proof.node q94 q92
                                    have q153 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q151 (@RankCircuits.Cash.Proof.aj ℝ q18 q152 q104)
                                    let q154 := RankCircuits.Cash.Proof.node q152 q104
                                    have q155 := @RankCircuits.Cash.Proof.aj ℝ q18 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q154
                                    have q156 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q153 q155
                                    have q157 := @RankCircuits.Cash.Proof.aj ℝ q18 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q154) (RankCircuits.Cash.Proof.node q112 q114)
                                    have q158 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q156 q157
                                    have q160 := @RankCircuits.Cash.Proof.epsL ℝ q18 (RankCircuits.Cash.Proof.pre q4 60 RankCircuits.Cash.Proof.eps)
                                    have q161 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q160 rfl
                                    have q162 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q93 RankCircuits.Cash.Proof.eps q93 60 (@RankCircuits.Cash.Proof.epsR ℝ q18 q93)
                                    have q163 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q162 (@Eq.refl Bool true)
                                    have q164 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q91 RankCircuits.Cash.Proof.eps q91 60 (@RankCircuits.Cash.Proof.epsR ℝ q18 q91)
                                    have q165 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q164 (@Eq.refl Bool true)
                                    let q166 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 60 q93)
                                    let q167 := RankCircuits.Cash.Proof.pre q4 60 q91
                                    let q168 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q167
                                    have q169 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q163 q165 (@RankCircuits.Cash.Proof.ajs ℝ q18 q166 q168)
                                    have q170 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q103 RankCircuits.Cash.Proof.eps q103 60 (@RankCircuits.Cash.Proof.epsR ℝ q18 q103)
                                    have q171 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q170 (@Eq.refl Bool true)
                                    let q172 := RankCircuits.Cash.Proof.node q168 q166
                                    let q173 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 60 q103)
                                    have q174 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q169 q171 (@RankCircuits.Cash.Proof.ajs ℝ q18 q172 q173)
                                    have q175 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q161 q174 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q176 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q111 RankCircuits.Cash.Proof.eps q111 60 (@RankCircuits.Cash.Proof.epsR ℝ q18 q111)
                                    have q177 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q176 (@Eq.refl Bool true)
                                    have q178 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q113 RankCircuits.Cash.Proof.eps q113 60 (@RankCircuits.Cash.Proof.epsR ℝ q18 q113)
                                    have q179 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q178 (@Eq.refl Bool true)
                                    let q180 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 60 q111)
                                    let q181 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 60 q113)
                                    have q182 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q177 q179 (@RankCircuits.Cash.Proof.ajs ℝ q18 q180 q181)
                                    have q183 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q175 q182 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q185 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 2 1 q118) rfl
                                    have q186 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 1 1 q118) rfl
                                    have q187 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q4 _ (@RankCircuits.Cash.Proof.normAtom ℝ q18 q4)) q186
                                    have q188 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q187 (@RankCircuits.Cash.Proof.normAtom ℝ q18 q4) q185
                                    have q189 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 3 3 q118) rfl
                                    have q190 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q188 q189
                                    have q191 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 6 1 q118) rfl
                                    have q192 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q190 (@RankCircuits.Cash.Proof.normAtom ℝ q18 q4) q191
                                    have q193 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 7 7 q118) rfl
                                    have q194 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q192 q193
                                    have q195 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 14 1 q118) rfl
                                    have q196 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q194 (@RankCircuits.Cash.Proof.normAtom ℝ q18 q4) q195
                                    have q197 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 15 15 q118) rfl
                                    have q198 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q196 q197
                                    have q199 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 30 30 q118) rfl
                                    have q200 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q198 q199
                                    have q201 := RankCircuits.Cash.Proof.preL q4 _ _ _ 60 (@RankCircuits.Cash.Proof.epsL ℝ q18 q56)
                                    have q202 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q201 rfl
                                    have q203 := @RankCircuits.Cash.Proof.ajs ℝ q18 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 60 q56)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                    have q204 := Grains.Proof.invert _ _ _ _ _ q200 (@RankCircuits.Cash.Proof.normAtom ℝ q18 (q5⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q17 rfl) q202 q203
                                    have q205 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q18 q49) (@Eq.refl Bool true)
                                    have q206 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q56 RankCircuits.Cash.Proof.eps q56 1 (@RankCircuits.Cash.Proof.epsR ℝ q18 q56)
                                    have q207 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q56 q44 q86 400 q206
                                    have q208 := @RankCircuits.Cash.Proof.preL ℝ _ q4 q56 q49 q91 60 q207
                                    have q209 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q208 rfl
                                    let q210 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q49
                                    let q211 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q167
                                    have q212 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q205 q209 (@RankCircuits.Cash.Proof.ajs ℝ q18 q210 q211)
                                    have q213 := @RankCircuits.Cash.Proof.cLeaf ℝ q18 q167 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q214 := @RankCircuits.Cash.Proof.left0 ℝ _ q168 q166 q211 RankCircuits.Cash.Proof.z q166 q213 (@RankCircuits.Cash.Proof.azl ℝ q18 q166)
                                    let q215 := RankCircuits.Cash.Proof.node q166 q210
                                    have q216 := @RankCircuits.Cash.Proof.right0 ℝ _ q211 q210 q172 q166 q215 q214 (@RankCircuits.Cash.Proof.aj ℝ q18 q166 q210)
                                    have q217 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q216 (@RankCircuits.Cash.Proof.aj ℝ q18 q173 q215)
                                    let q218 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 60 RankCircuits.Cash.Proof.eps)
                                    let q219 := RankCircuits.Cash.Proof.node q173 q215
                                    have q220 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q217 (@RankCircuits.Cash.Proof.aj ℝ q18 q218 q219)
                                    have q221 := @RankCircuits.Cash.Proof.aj ℝ q18 (RankCircuits.Cash.Proof.node q218 q219) (RankCircuits.Cash.Proof.node q181 q180)
                                    have q222 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q220 q221
                                    have q224 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 60 1 q118) rfl
                                    have q225 := RankCircuits.Cash.Proof.preB q4 _ _ _ 60 1 (@RankCircuits.Cash.Proof.epsR ℝ q18 q93)
                                    have q226 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q225 rfl
                                    have q227 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q49 RankCircuits.Cash.Proof.eps q49 1 (@RankCircuits.Cash.Proof.epsR ℝ q18 q49)
                                    have q228 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q227 (@Eq.refl Bool true)
                                    let q229 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 61 q93)
                                    let q230 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 1 q49)
                                    have q231 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q226 q228 (@RankCircuits.Cash.Proof.ajs ℝ q18 q229 q230)
                                    have q232 := RankCircuits.Cash.Proof.preB q4 _ _ _ 60 1 (@RankCircuits.Cash.Proof.epsR ℝ q18 q103)
                                    have q233 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q232 rfl
                                    let q234 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 61 q103)
                                    let q235 := RankCircuits.Cash.Proof.node q230 q229
                                    have q236 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q233 q231 (@RankCircuits.Cash.Proof.aj ℝ q18 q234 q235)
                                    have q237 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q224 q236 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                    have q238 := RankCircuits.Cash.Proof.preB q4 _ _ _ 60 1 (@RankCircuits.Cash.Proof.epsR ℝ q18 q113)
                                    have q239 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q238 rfl
                                    have q240 := RankCircuits.Cash.Proof.preB q4 _ _ _ 60 1 (@RankCircuits.Cash.Proof.epsR ℝ q18 q111)
                                    have q241 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q240 rfl
                                    let q242 := RankCircuits.Cash.Proof.pre q4 61 q113
                                    let q243 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q242
                                    let q244 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 61 q111)
                                    have q245 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q239 q241 (@RankCircuits.Cash.Proof.aj ℝ q18 q243 q244)
                                    let q246 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q234 q235) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 61 RankCircuits.Cash.Proof.eps))
                                    let q247 := RankCircuits.Cash.Proof.node q243 q244
                                    have q248 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q237 q245 (@RankCircuits.Cash.Proof.ajs ℝ q18 q246 q247)
                                    have q250 := RankCircuits.Cash.Proof.preR q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q18 q68)
                                    have q251 := @RankCircuits.Cash.Proof.preB ℝ _ q4 q68 q49 q113 1 60 (RankCircuits.Cash.Proof.preR q6 _ _ _ 400 q250)
                                    have q252 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q251 rfl
                                    let q253 := RankCircuits.Cash.Proof.pre q4 60 q49
                                    have q254 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q18 q253) (@Eq.refl Bool true)
                                    let q255 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q253
                                    let q256 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q242
                                    have q257 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q254 q252 (@RankCircuits.Cash.Proof.ajs ℝ q18 q255 q256)
                                    have q258 := RankCircuits.Cash.Proof.preL q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q18 q68)
                                    have q259 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q258 rfl
                                    have q260 := @RankCircuits.Cash.Proof.ajs ℝ q18 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 1 q68)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                    have q261 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q18 q4) (@RankCircuits.Cash.Proof.normAtom ℝ q18 (q4⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q55 rfl) q259 q260
                                    have q262 := @RankCircuits.Cash.Proof.cLeaf ℝ q18 q242 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q263 := @RankCircuits.Cash.Proof.left0 ℝ _ q243 q244 q256 RankCircuits.Cash.Proof.z q244 q262 (@RankCircuits.Cash.Proof.azl ℝ q18 q244)
                                    let q264 := RankCircuits.Cash.Proof.node q244 q255
                                    have q265 := @RankCircuits.Cash.Proof.right0 ℝ _ q256 q255 q247 q244 q264 q263 (@RankCircuits.Cash.Proof.aj ℝ q18 q244 q255)
                                    have q266 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q265 (@RankCircuits.Cash.Proof.aj ℝ q18 q264 q246)
                                    have q268 := Grains.Proof.pre_pos _ 1 _ q14 Grains.Proof.eps_pos
                                    have q269 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q4 q111 _ _ 61 (@RankCircuits.Cash.Proof.preR ℝ _ q23 q111 _ q111 1
                                      (@RankCircuits.Cash.Proof.epsR ℝ q18 q111))) rfl
                                    have q270 := RankCircuits.Cash.Proof.preR q23 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q18 q49)
                                    have q271 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q4 _ _ _ 60 q270) rfl
                                    let q272 := RankCircuits.Cash.Proof.pre q4 61 (RankCircuits.Cash.Proof.pre q23 1 q111)
                                    let q273 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q272
                                    let q274 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 60 q50)
                                    have q275 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q269 q271 (@RankCircuits.Cash.Proof.ajs ℝ q18 q273 q274)
                                    have q276 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q4 _ _ _ 1 q270) rfl
                                    have q277 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q4 q93 _ _ 61 (@RankCircuits.Cash.Proof.preR ℝ _ q23 q93 _ q93 1
                                      (@RankCircuits.Cash.Proof.epsR ℝ q18 q93))) rfl
                                    let q278 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 1 q50)
                                    let q279 := RankCircuits.Cash.Proof.pre q23 1 q93
                                    let q280 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 61 q279)
                                    have q281 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q276 q277 (@RankCircuits.Cash.Proof.ajs ℝ q18 q278 q280)
                                    have q282 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q4 q103 _ _ 61 (@RankCircuits.Cash.Proof.preR ℝ _ q23 q103 _ q103 1
                                      (@RankCircuits.Cash.Proof.epsR ℝ q18 q103))) rfl
                                    let q283 := RankCircuits.Cash.Proof.pre q23 1 q103
                                    let q284 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 61 q283)
                                    let q285 := RankCircuits.Cash.Proof.node q280 q278
                                    have q286 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q282 q281 (@RankCircuits.Cash.Proof.aj ℝ q18 q284 q285)
                                    let q287 := RankCircuits.Cash.Proof.pre q23 1 RankCircuits.Cash.Proof.eps
                                    have q288 := RankCircuits.Cash.Proof.preL q4 _ _ _ 61 (@RankCircuits.Cash.Proof.epsL ℝ q18 q287)
                                    have q289 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q288 rfl
                                    let q290 := RankCircuits.Cash.Proof.node q284 q285
                                    let q291 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 61 q287)
                                    have q292 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q286 q289 (@RankCircuits.Cash.Proof.aj ℝ q18 q290 q291)
                                    have q293 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q275 q292 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                    have q295 := RankCircuits.Cash.Proof.preL q23 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q18 q78)
                                    have q296 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q295 rfl
                                    have q297 := @RankCircuits.Cash.Proof.ajs ℝ q18 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q23 1 q78)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                    have q298 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q18 q23) (@RankCircuits.Cash.Proof.normAtom ℝ q18 (q23⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q268 rfl) q296 q297
                                    let q299 := RankCircuits.Cash.Proof.pre q4 61 q21
                                    have q300 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q18 q299) (@Eq.refl Bool true)
                                    have q301 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q4 _ q21 _ 61 (@RankCircuits.Cash.Proof.preL ℝ _ q23 q78 q21 q111 1 q107)) rfl
                                    let q302 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q299
                                    let q303 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q272
                                    have q304 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q300 q301 (@RankCircuits.Cash.Proof.ajs ℝ q18 q302 q303)
                                    have q305 := @RankCircuits.Cash.Proof.cLeaf ℝ q18 q272 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q306 := @RankCircuits.Cash.Proof.right0 ℝ _ q303 q302 q273 RankCircuits.Cash.Proof.z q302 q305 (@RankCircuits.Cash.Proof.azl ℝ q18 q302)
                                    let q307 := RankCircuits.Cash.Proof.node q274 q302
                                    have q308 := @RankCircuits.Cash.Proof.left1 ℝ _ q274 q273 (RankCircuits.Cash.Proof.node q303 q302) q302 q307 q306 (@RankCircuits.Cash.Proof.aj ℝ q18 q274 q302)
                                    have q309 := @RankCircuits.Cash.Proof.aj ℝ q18 (RankCircuits.Cash.Proof.node q290 q291) q307
                                    have q310 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q308 q309
                                    have q312 := RankCircuits.Cash.Proof.preB q4 _ _ _ 1 60 (@RankCircuits.Cash.Proof.epsL ℝ q18 q21)
                                    have q313 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q312 rfl
                                    have q314 := @RankCircuits.Cash.Proof.preB ℝ _ q4 RankCircuits.Cash.Proof.eps q50 q50 1 59 (@RankCircuits.Cash.Proof.epsL ℝ q18 q50)
                                    have q315 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q314 (@Eq.refl Bool true)
                                    have q316 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q313 q315 (@RankCircuits.Cash.Proof.ajs ℝ q18 q302 q274)
                                    have q317 := RankCircuits.Cash.Proof.preL q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q18 q50)
                                    have q318 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q317 rfl
                                    have q319 := @RankCircuits.Cash.Proof.preB ℝ _ q4 RankCircuits.Cash.Proof.eps q279 q279 1 60 (@RankCircuits.Cash.Proof.epsL ℝ q18 q279)
                                    have q320 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q319 (@Eq.refl Bool true)
                                    have q321 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q318 q320 (@RankCircuits.Cash.Proof.ajs ℝ q18 q278 q280)
                                    have q322 := @RankCircuits.Cash.Proof.preB ℝ _ q4 RankCircuits.Cash.Proof.eps q283 q283 1 60 (@RankCircuits.Cash.Proof.epsL ℝ q18 q283)
                                    have q323 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q322 (@Eq.refl Bool true)
                                    have q324 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q323 q321 (@RankCircuits.Cash.Proof.aj ℝ q18 q284 q285)
                                    have q325 := RankCircuits.Cash.Proof.preB q4 _ _ _ 1 60 (@RankCircuits.Cash.Proof.epsL ℝ q18 q287)
                                    have q326 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q325 rfl
                                    have q327 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q324 q326 (@RankCircuits.Cash.Proof.aj ℝ q18 q290 q291)
                                    have q328 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q316 q327 (@RankCircuits.Cash.Proof.ajs ℝ _ q307 _)
                                    have q330 := @RankCircuits.Cash.Proof.cLeaf ℝ q18 q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    let q331 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 60 q279)
                                    have q332 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q330 (@RankCircuits.Cash.Proof.azl ℝ q18 q331)
                                    let q333 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 60 q283)
                                    have q334 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q332 (@RankCircuits.Cash.Proof.aj ℝ q18 q333 q331)
                                    let q335 := RankCircuits.Cash.Proof.node q333 q331
                                    let q336 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 60 q287)
                                    have q337 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q334 (@RankCircuits.Cash.Proof.aj ℝ q18 q335 q336)
                                    have q338 := @RankCircuits.Cash.Proof.cLeaf ℝ q18 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    let q339 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 60 q21)
                                    have q340 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q338 (@RankCircuits.Cash.Proof.azr ℝ q18 q339)
                                    have q341 := @RankCircuits.Cash.Proof.aj ℝ q18 q339 (RankCircuits.Cash.Proof.node q335 q336)
                                    have q342 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q340 q337 q341
                                    have q344 := RankCircuits.Cash.Proof.preL q4 _ _ _ 60 (@RankCircuits.Cash.Proof.epsL ℝ q18 q279)
                                    have q345 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q344 rfl
                                    have q346 := RankCircuits.Cash.Proof.preL q4 _ _ _ 60 (@RankCircuits.Cash.Proof.epsL ℝ q18 q283)
                                    have q347 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q346 rfl
                                    have q348 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q345 q347 (@RankCircuits.Cash.Proof.ajs ℝ q18 q331 q333)
                                    have q349 := RankCircuits.Cash.Proof.preL q4 _ _ _ 60 (@RankCircuits.Cash.Proof.epsL ℝ q18 q287)
                                    have q350 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q349 rfl
                                    have q351 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q348 q350 (@RankCircuits.Cash.Proof.aj ℝ q18 q335 q336)
                                    have q352 := RankCircuits.Cash.Proof.preL q4 _ _ _ 60 (@RankCircuits.Cash.Proof.epsL ℝ q18 q21)
                                    have q353 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q352 rfl
                                    have q354 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q353 q351 q341
                                    have q356 := @RankCircuits.Cash.Proof.cLeaf ℝ q18 q98 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q357 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q18 q2) q356
                                    let q358 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q98
                                    have q359 := @RankCircuits.Cash.Proof.aj ℝ q18 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q75) q358
                                    have q360 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q67 q357 q359
                                    have q361 := @RankCircuits.Cash.Proof.cLeaf ℝ q18 q98 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q362 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q76 q361 q77
                                    have q363 := @RankCircuits.Cash.Proof.cLeaf ℝ q18 q75 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q364 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q363 q356 q77
                                    have q365 := RankCircuits.Cash.Proof.normNeg _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q360 q362) q364
                                    let q366 := |Db.rkey p t - q2|
                                    let q367 := RankCircuits.Cash.Proof.pre q366 1 RankCircuits.Cash.Proof.eps
                                    let q368 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q367
                                    have q369 := @RankCircuits.Cash.Proof.ajs ℝ q18 q368 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q75) q358)
                                    have q370 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q18 q366) q365 q369
                                    have q371 := @RankCircuits.Cash.Rules.abs_rule ℝ q18 (Db.rkey p t - q2)
                                    have q372 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q370 (And.left (And.right (And.right q371)))
                                    have q373 := Grains.Proof.pos (⟨1, 0, 0⟩) _ (Grains.Proof.pre_pos _ 1 _ q14 q16) rfl
                                    have q374 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q367 RankCircuits.Cash.Proof.eps q367 400 (@RankCircuits.Cash.Proof.epsR ℝ q18 q367)
                                    let q375 := RankCircuits.Cash.Proof.pre q6 400 q367
                                    have q376 := @RankCircuits.Cash.Proof.preR ℝ _ q23 q367 q21 q375 1 q374
                                    have q377 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q376 (@Eq.refl Bool true)
                                    have q378 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q23 _ _ _ 1 q89) rfl
                                    have q379 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q23 _ _ _ 1 q99) rfl
                                    let q380 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q279
                                    let q381 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q283
                                    have q382 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q378 q379 (@RankCircuits.Cash.Proof.aj ℝ q18 q380 q381)
                                    let q383 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q23 1 q375)
                                    have q384 := @RankCircuits.Cash.Proof.ajs ℝ q18 (RankCircuits.Cash.Proof.node q380 q381) q383
                                    have q385 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q382 q377 q384
                                    have q386 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q372 q373 q385
                                    let q387 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q21
                                    have q388 := @RankCircuits.Cash.Proof.cLeaf ℝ q18 q279 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q389 := @RankCircuits.Cash.Proof.cLeaf ℝ q18 q283 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q390 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q279) (RankCircuits.Cash.Proof.leaf
                                      ⟨1, 0, 0⟩ q283) q380 q381 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q388 q389 q77
                                    let q391 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q287
                                    have q392 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q390 (@RankCircuits.Cash.Proof.azl ℝ q18 q391)
                                    have q393 := @RankCircuits.Cash.Proof.aj ℝ q18 (RankCircuits.Cash.Proof.node q387 q383) q391
                                    have q394 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q18 q387 q383) q392 q393
                                    have q396 := Grains.Proof.pre_pos _ 500 _ q15 Grains.Proof.eps_pos
                                    have q397 := RankCircuits.Cash.Proof.preB q6 _ _ _ 400 500 q118
                                    have q398 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q397 rfl
                                    have q399 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q23 q375 _ _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q6 q367 _ q367 400 500
                                      (@RankCircuits.Cash.Proof.epsR ℝ q18 q367))) rfl
                                    let q400 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q6 900 RankCircuits.Cash.Proof.eps)
                                    let q401 := RankCircuits.Cash.Proof.pre q23 1 (RankCircuits.Cash.Proof.pre q6 900 q367)
                                    let q402 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q401
                                    have q403 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q398 q399 (@RankCircuits.Cash.Proof.aj ℝ q18 q400 q402)
                                    let q404 := RankCircuits.Cash.Proof.pre q6 500 RankCircuits.Cash.Proof.eps
                                    have q405 := RankCircuits.Cash.Proof.preL q23 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q18 q404)
                                    have q406 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q405 rfl
                                    let q407 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q23 1 q404)
                                    have q408 := @RankCircuits.Cash.Proof.aj ℝ q18 (RankCircuits.Cash.Proof.node q400 q402) q407
                                    have q409 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q403 q406 q408
                                    let q411 := q6 ^ 500
                                    let q412 := RankCircuits.Cash.Proof.pre q411⁻¹ 1 RankCircuits.Cash.Proof.eps
                                    have q413 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q18 q412) (@Eq.refl Bool true)
                                    have q414 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q18) (@RankCircuits.Cash.Proof.normAtom ℝ q18 (q411⁻¹)) q413
                                    have q415 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q18 1 q411) q414
                                    have q416 := @RankCircuits.Cash.Proof.cLeaf ℝ q18 q367 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    let q417 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q367
                                    have q418 := @RankCircuits.Cash.Proof.normNeg ℝ _ q366 q368 q417 (@RankCircuits.Cash.Proof.normAtom ℝ q18 q366) q416
                                    let q419 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q412
                                    have q420 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q415 q418 (@RankCircuits.Cash.Proof.ajs ℝ q18 q419 q417)
                                    have q421 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q420 (tag_err e n h)
                                    have q422 := RankCircuits.Cash.Proof.preR q6 _ _ _ 500 (@RankCircuits.Cash.Proof.epsR ℝ q18 q367)
                                    have q423 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q422 rfl
                                    have q424 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q412 RankCircuits.Cash.Proof.eps q412 500 (@RankCircuits.Cash.Proof.epsR ℝ q18 q412)
                                    have q425 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q424 (@Eq.refl Bool true)
                                    let q426 := RankCircuits.Cash.Proof.pre q6 500 q412
                                    let q427 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q426
                                    have q428 := @RankCircuits.Cash.Proof.aj ℝ q18 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q6 500 q367)) q427
                                    have q429 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q423 q425 q428
                                    have q430 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q421 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q396 rfl) q429
                                    have q431 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 7 7 q118) rfl
                                    have q432 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 6 1 q118) rfl
                                    have q433 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q124 (@RankCircuits.Cash.Proof.normAtom ℝ q18 q6) q432
                                    have q434 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q433 q431
                                    have q435 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 14 1 q118) rfl
                                    have q436 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q434 (@RankCircuits.Cash.Proof.normAtom ℝ q18 q6) q435
                                    have q437 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 15 15 q118) rfl
                                    have q438 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q436 q437
                                    have q439 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 30 1 q118) rfl
                                    have q440 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q438 (@RankCircuits.Cash.Proof.normAtom ℝ q18 q6) q439
                                    have q441 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 31 31 q118) rfl
                                    have q442 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q440 q441
                                    have q443 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 62 62 q118) rfl
                                    have q444 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q442 q443
                                    have q445 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 124 1 q118) rfl
                                    have q446 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q444 (@RankCircuits.Cash.Proof.normAtom ℝ q18 q6) q445
                                    have q447 := RankCircuits.Cash.Proof.preB q6 _ _ _ 125 125 q118
                                    have q448 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q447 rfl
                                    have q449 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q446 q448
                                    have q450 := RankCircuits.Cash.Proof.preB q6 _ _ _ 250 250 q118
                                    have q451 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q450 rfl
                                    have q452 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q449 q451
                                    have q453 := RankCircuits.Cash.Proof.preL q6 _ _ _ 500 (@RankCircuits.Cash.Proof.epsL ℝ q18 q412)
                                    have q454 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q453 rfl
                                    have q455 := @RankCircuits.Cash.Proof.ajs ℝ q18 q427 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                    let q456 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q404
                                    have q457 := Grains.Proof.invert q411 q456 q419 q427 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q427) q452 (@RankCircuits.Cash.Proof.normAtom ℝ q18
                                      (q411⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q396 rfl) q454 q455
                                    have q458 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q18 q426) (@Eq.refl Bool true)
                                    have q459 := @RankCircuits.Cash.Proof.aj ℝ q18 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q426)
                                    have q460 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q145 q458 q459
                                    have q461 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q430 (RankCircuits.Cash.Proof.heqMul _ _ _ q457 q460) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
                                      (@RankCircuits.Cash.Proof.left1 ℝ _ _ q427 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q426 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                    have q462 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q18 q24) rfl
                                    have q463 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q23 _ q21 _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q6 q367 _ q367 500 400
                                      (@RankCircuits.Cash.Proof.epsR ℝ q18 q367))) rfl
                                    let q464 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q24
                                    have q465 := @RankCircuits.Cash.Proof.ajs ℝ q18 q464 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q401)
                                    have q466 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q462 q463 q465
                                    have q467 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q461 q373 q466
                                    have q469 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q397 rfl
                                    have q470 := RankCircuits.Cash.Proof.preR q23 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q18 q21)
                                    have q471 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q470 rfl
                                    have q472 := RankCircuits.Cash.Proof.preB q6 _ _ _ 400 100 q118
                                    have q473 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q23 _ _ _ 1 q472) rfl
                                    have q474 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q471 q473 (@RankCircuits.Cash.Proof.aj ℝ q18 q464 q407)
                                    have q475 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q469 q474 (@RankCircuits.Cash.Proof.aj ℝ _ q400 _)
                                    have q477 := Grains.Proof.step _ _ _ q14 (@Grains.Proof.head q23 q6 1000000 _ (@Grains.Proof.tail q4 q23 64 _ q13)) 100 500 _ 400 _ _ (Grains.Proof.nil q6) rfl
                                    have q478 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q11 q12) (Grains.Proof.head _ _ _ _ q13) 1 0 _ 399999999 (RankCircuits.Cash.Proof.pre q6 100 RankCircuits.Cash.Proof.eps) q404 q477 rfl
                                    let q479 := RankCircuits.Cash.Proof.pre q23 1 (RankCircuits.Cash.Proof.pre q6 100 RankCircuits.Cash.Proof.eps)
                                    have q480 := Grains.Proof.step _ _ _ q11 q12 0 0 _ 25599999936 q479 q404 q478 rfl
                                    have q481 := Grains.Proof.step _ _ _ q10 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                      (Scale.grain P.s))))) 0 0 _ 819199997952 q479 q404 q480 rfl
                                    have q482 := Grains.Proof.step _ _ _ q9 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 26214399934464 q479 q404 q481 rfl
                                    have q483 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q8 0 0 _ 26214399934464 q479 q404 q482 rfl
                                    have q484 := Grains.Proof.repay 1000000 26214399934464 13 q479 q404 (RankCircuits.Cash.Proof.node q456 (RankCircuits.Cash.Proof.leaf
                                      ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q479)) (Grains.Proof.b_one 1000000 rfl) q483 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ q456)
                                    have q485 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                      (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q18 q404) rfl
                                    have q486 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                      (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q18 q479) rfl
                                    let q487 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q404
                                    let q488 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q479
                                    have q489 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q485 q486 (@RankCircuits.Cash.Proof.aj ℝ q18 q487 q488)
                                    have q490 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q484 q32 q489
                                    have q491 := Grains.Proof.step _ _ _ q14 (@Grains.Proof.head q23 q6 1000000 _ (@Grains.Proof.tail q4 q23 64 _ q13)) 0 500 _ 500 _ _ (Grains.Proof.nil q6) rfl
                                    have q492 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q11 q12) (Grains.Proof.head _ _ _ _ q13) 1 0 _ 499999999 RankCircuits.Cash.Proof.eps q404 q491 rfl
                                    have q493 := Grains.Proof.step _ _ _ q11 q12 0 0 _ 31999999936 q287 q404 q492 rfl
                                    have q494 := Grains.Proof.step _ _ _ q10 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                      (Scale.grain P.s))))) 0 0 _ 1023999997952 q287 q404 q493 rfl
                                    have q495 := Grains.Proof.step _ _ _ q9 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 32767999934464 q287 q404 q494 rfl
                                    have q496 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q8 0 0 _ 32767999934464 q287 q404 q495 rfl
                                    have q497 := Grains.Proof.repay 1000000 32767999934464 13 q287 q404 (RankCircuits.Cash.Proof.node q456 (RankCircuits.Cash.Proof.leaf
                                      ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q287)) (Grains.Proof.b_one 1000000 rfl) q496 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ q456)
                                    have q498 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                      (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q18 q287) rfl
                                    let q499 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q287
                                    have q500 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q485 q498 (@RankCircuits.Cash.Proof.aj ℝ q18 q487 q499)
                                    have q501 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q497 q32 q500
                                    have q502 := @RankCircuits.Cash.Proof.aLeaf ℝ q18 q404 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                      (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                    let q503 := RankCircuits.Cash.Proof.node q499 q488
                                    have q504 := @RankCircuits.Cash.Proof.aj ℝ q18 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q404) q503
                                    have q505 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q502 (@RankCircuits.Cash.Proof.ajs ℝ q18 q488 q499) q504
                                    have q506 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q490 q501 q505
                                    have q507 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q396 rfl
                                    have q508 := @RankCircuits.Cash.Proof.aLeaf ℝ q18 q404 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                      (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                    have q509 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q508 (@RankCircuits.Cash.Proof.aj ℝ q18 q456 q503)
                                    have q510 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q506 q507 q509
                                    have q512 := fun (q1 : ¬q2 + q3 / q5 + 1 / q7 ≤ Db.rkey p t + Scale.slack P.s q3) => have q85 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q84
                                      (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q117 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q85 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q16 rfl) q116 :);
                                      have q159 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q117 (RankCircuits.Cash.Proof.heqMul _ _ _ q144 q149) q158 :);
                                      have q184 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q159 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q17 rfl) q183 :);
                                      have q223 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q184 (RankCircuits.Cash.Proof.heqMul _ _ _ q204 q212) q222 :);
                                      have q249 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q223 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q55 rfl) q248 :);
                                      have q267 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q249 (RankCircuits.Cash.Proof.heqMul _ _ _ q261 q257) q266 :);
                                      have q294 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q267 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q268 rfl) q293 :);
                                      have q311 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q294 (RankCircuits.Cash.Proof.heqMul _ _ _ q298 q304) q310 :);
                                      have q329 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q55 rfl) q311 q328 :);
                                      have q343 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q54 q329 q342 :); have q355 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos
                                      (⟨1, 0, 0⟩) _ q17 rfl) q343 q354 :); have q395 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q355 q386 q394 :);
                                      have q410 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q395 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q396 rfl) q409 :);
                                      have q468 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q410 q467 (@RankCircuits.Cash.Proof.both ℝ _ _ q407 _ q464 q400 _ _
                                      (@RankCircuits.Cash.Proof.left1 ℝ _ q400 q402 _ _ q400 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q401 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q400))
                                      (@RankCircuits.Cash.Proof.ajs ℝ _ q407 q464) (@RankCircuits.Cash.Proof.aj ℝ _ q400 _)) :); have q476 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos
                                      (⟨1, 0, 0⟩) _ q16 rfl) q468 q475 :); have q511 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q476 q510 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q456 q503 _ _ _
                                      (@RankCircuits.Cash.Proof.cLeaf ℝ _ q404 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.both ℝ _ q391 _ q499 q488 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q287 _ _ (@Eq.refl Bool true))
                                      (@RankCircuits.Cash.Proof.cLeaf ℝ _ q479 _ _ (@Eq.refl Bool true)) q77) q77) :); (RankCircuits.Cash.Proof.hfalse q511 :)
                                    exact Classical.byContradiction q512))

set_option maxHeartbeats 4000000 in
/-- Cut tickets via split witnesses in the snapshot. -/
theorem cut {f} (hf : B.Knows f) : Cut p f := by
  have hk : B.Visible f.k := .inl hf
  have hi : B.Visible f.i := .inl (hf.child true)
  have k := n.ready.witness hf false
  have i := n.ready.witness hf true
  have kr := k.rate
  have ir := i.rate
  rw [if_neg Bool.false_ne_true] at kr
  rw [if_pos rfl] at ir
  have ek := e.tag_err n hk
  have ei := e.tag_err n hi
  have en := e.wr_err n _ hf.small
  change |f.src.total p.rkey - _| ≤ _ at en
  have v := f.shape.vol_nonneg
  have size : f.input.slots.size ≤ _ := hf.good.size
  refine ⟨?_,?_,?_,?_⟩
  · rw [e.proj _ hf.small]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Db.proj x.w.q (Mask.portfolio s.mask (Catalog.Fork.input f))
     let q3 := q2 - Db.rkey p (Catalog.Fork.i f)
     let q4 := |q3|
     let q5 : ℝ := Nat.cast P.s.M
     let q6 := q5⁻¹
     let q8 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q9 := |q3|
     have q10 := @RankCircuits.Cash.Proof.normAtom ℝ q8 (Db.rkey p (Catalog.Fork.i f))
     let q11 := RankCircuits.Cash.Proof.pre (Db.rkey p (Catalog.Fork.i f)) 1 RankCircuits.Cash.Proof.eps
     have q12 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q13 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
     let q14 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q13
     let q15 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q11
     have q16 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q10 q12) (@RankCircuits.Cash.Proof.aj ℝ q8 q14 q15)
     let q17 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
     have q18 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q19 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q4) q18
     let q20 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q17
     let q21 := RankCircuits.Cash.Proof.node q20 q15
     have q22 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q8 q15 q20) (@RankCircuits.Cash.Proof.aj ℝ q8 q14 q21)
     have q23 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q16 q19 q22
     have q25 := fun (q7 : q9 = q3) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q23 q7
     have q27 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q28 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q29 := @RankCircuits.Cash.Proof.azl ℝ q8 RankCircuits.Cash.Proof.z
     have q30 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q27 q28 q29
     let q31 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q11
     let q32 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q13
     let q33 := RankCircuits.Cash.Proof.node q20 q31
     have q34 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q8 q31 q20) (@RankCircuits.Cash.Proof.aj ℝ q8 q32 q33)
     have q35 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q16 q30) q19 q34
     have q37 := fun (q26 : q9 = -q3) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q35 q26
     have q38 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q8 q3)
     have q40 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
     have q41 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q40
     have q42 := Grains.Proof.lower _ _ _ q41 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
     have q43 := Grains.Proof.lower _ _ _ q42 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q44 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q45 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q46 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q43 q44) (Grains.Proof.head _ _ _ _ q45)
     have q47 := Grains.Proof.lower _ _ _ q46 (@Grains.Proof.head q5 _ 1000000 _ (@Grains.Proof.tail _ q5 64 _ q45))
     have q48 := Grains.Proof.pre_pos _ 400 _ q47 Grains.Proof.eps_pos
     let q49 := (s.mask.tag (Catalog.Fork.child f true)).rate
     have q50 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q2) q27
     have q51 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q49) q50 (@RankCircuits.Cash.Proof.ajs ℝ _ _ q32)
     have q52 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q53 := RankCircuits.Cash.Proof.pre q49 1 RankCircuits.Cash.Proof.eps
     have q54 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q55 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q52 q54 q29
     have q56 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q53 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q57 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q53
     let q58 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q53
     have q59 := @RankCircuits.Cash.Proof.both ℝ _ q14 q57 q32 q58 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q27 q56 q29
     have q60 := RankCircuits.Cash.Proof.normNeg _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q51 q55) q59
     let q61 := q49 - q2
     let q62 := |q61|
     let q63 := RankCircuits.Cash.Proof.pre q62 1 RankCircuits.Cash.Proof.eps
     let q64 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q63
     have q65 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q32 q64) q58
     have q66 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q8 q64 q32) q65
     have q67 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q62) q60 q66
     have q68 := @And.right (0 ≤ |q61|) (q61 ≤ |q61| ∧ -q61 ≤ |q61| ∧ (|q61| = q61 ∨ |q61| = -q61)) (@RankCircuits.Cash.Rules.abs_rule ℝ q8 q61)
     have q69 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q67 (And.left (And.right q68))
     let q70 : ℝ := Nat.cast (Scale.T P.s)
     have q71 := RankCircuits.Cash.Proof.preR q70 _ _ _ 400 (@RankCircuits.Cash.Proof.epsR ℝ q8 q13)
     have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q71 rfl
     have q73 := @RankCircuits.Cash.Proof.preR ℝ _ q70 q63 RankCircuits.Cash.Proof.eps q63 400 (@RankCircuits.Cash.Proof.epsR ℝ q8 q63)
     have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q73 (@Eq.refl Bool true)
     let q75 := RankCircuits.Cash.Proof.pre q70 400 q13
     let q76 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q75
     let q77 := RankCircuits.Cash.Proof.pre q70 400 q63
     let q78 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q77
     have q79 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q72 q74 (@RankCircuits.Cash.Proof.aj ℝ q8 q76 q78)
     have q80 := @RankCircuits.Cash.Proof.preR ℝ _ q70 q53 RankCircuits.Cash.Proof.eps q53 400 (@RankCircuits.Cash.Proof.epsR ℝ q8 q53)
     have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q80 (@Eq.refl Bool true)
     let q82 := RankCircuits.Cash.Proof.pre q70 400 q53
     let q83 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q82
     have q84 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q76 q78) q83
     have q85 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q79 q81 q84
     have q86 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q69 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q48 rfl) q85
     let q87 := q70 ^ 400
     let q88 := RankCircuits.Cash.Proof.pre q87⁻¹ 1 RankCircuits.Cash.Proof.eps
     have q89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q88) (@Eq.refl Bool true)
     have q90 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q8) (@RankCircuits.Cash.Proof.normAtom ℝ q8 (q87⁻¹)) q89
     have q91 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q8 1 q87) q90
     have q92 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q93 := @RankCircuits.Cash.Proof.normNeg ℝ _ q62 q64 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q63) (@RankCircuits.Cash.Proof.normAtom ℝ q8 q62) q92
     have q94 := @RankCircuits.Cash.Proof.ajs ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q88) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q63)
     have q95 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q91 q93 q94
     have q96 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q95 ir
     have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q73 rfl
     have q98 := @RankCircuits.Cash.Proof.preR ℝ _ q70 q88 RankCircuits.Cash.Proof.eps q88 400 (@RankCircuits.Cash.Proof.epsR ℝ q8 q88)
     have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q98 (@Eq.refl Bool true)
     let q100 := RankCircuits.Cash.Proof.pre q70 400 q88
     let q101 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q100
     have q102 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q77) q101
     have q103 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q97 q99 q102
     have q104 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q96 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q48 rfl) q103
     have q105 := @RankCircuits.Cash.Proof.epsL ℝ q8 RankCircuits.Cash.Proof.eps
     have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q70 _ _ _ 1 1 q105) rfl
     have q107 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q70 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q70)) q106
     have q108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q70 _ _ _ 2 1 q105) rfl
     have q109 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q107 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q70) q108
     have q110 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q70 _ _ _ 3 3 q105) rfl
     have q111 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q109 q110
     have q112 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q70 _ _ _ 6 6 q105) rfl
     have q113 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q111 q112
     have q114 := RankCircuits.Cash.Proof.preB q70 _ _ _ 12 12 q105
     have q115 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q114 rfl
     have q116 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q113 q115
     have q117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q70 _ _ _ 24 1 q105) rfl
     have q118 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q116 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q70) q117
     have q119 := RankCircuits.Cash.Proof.preB q70 _ _ _ 25 25 q105
     have q120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q119 rfl
     have q121 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q118 q120
     have q122 := RankCircuits.Cash.Proof.preB q70 _ _ _ 50 50 q105
     have q123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q122 rfl
     have q124 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q121 q123
     have q125 := RankCircuits.Cash.Proof.preB q70 _ _ _ 100 100 q105
     have q126 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q125 rfl
     have q127 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q124 q126
     have q128 := RankCircuits.Cash.Proof.preB q70 _ _ _ 200 200 q105
     have q129 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q128 rfl
     have q130 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q127 q129
     have q131 := RankCircuits.Cash.Proof.preL q70 _ _ _ 400 (@RankCircuits.Cash.Proof.epsL ℝ q8 q88)
     have q132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q131 rfl
     have q133 := @RankCircuits.Cash.Proof.ajs ℝ q8 q101 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     let q134 := RankCircuits.Cash.Proof.pre q70 400 RankCircuits.Cash.Proof.eps
     have q135 := Grains.Proof.invert q87 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q134) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q88) q101 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q101) q130 (@RankCircuits.Cash.Proof.normAtom ℝ q8 (q87⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q48 rfl) q132 q133
     have q136 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q105 rfl
     have q137 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q100) (@Eq.refl Bool true)
     have q138 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q100)
     have q139 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q136 q137 q138
     have q140 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q104 (RankCircuits.Cash.Proof.heqMul _ _ _ q135 q139) (@RankCircuits.Cash.Proof.both ℝ _ _ q101 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q100 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
     have q141 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q76
     have q142 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q77 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q143 := @RankCircuits.Cash.Proof.left1 ℝ _ q76 q78 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q77) RankCircuits.Cash.Proof.z q76 q142 (@RankCircuits.Cash.Proof.azr ℝ q8 q76)
     have q144 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q143 q141
     have q145 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q76) q83
     have q146 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q144 q145
     have q147 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q86 q140 q146
     let q148 := RankCircuits.Cash.Proof.pre q70 500 RankCircuits.Cash.Proof.eps
     let q149 := RankCircuits.Cash.Proof.pre q5 1 q148
     have q150 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q149) (@Eq.refl Bool true)
     have q151 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q5 q75 q148 _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q70 q13 _ q13 400 500
       (@RankCircuits.Cash.Proof.epsR ℝ q8 q13))) rfl
     let q152 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q149
     let q153 := RankCircuits.Cash.Proof.pre q5 1 (RankCircuits.Cash.Proof.pre q70 900 q13)
     let q154 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q153
     have q155 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q150 q151 (@RankCircuits.Cash.Proof.ajs ℝ q8 q152 q154)
     have q156 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q5 q82 q148 _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q70 q53 _ q53 400 500
       (@RankCircuits.Cash.Proof.epsR ℝ q8 q53))) rfl
     let q157 := RankCircuits.Cash.Proof.pre q5 1 (RankCircuits.Cash.Proof.pre q70 900 q53)
     let q158 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q157
     have q159 := @RankCircuits.Cash.Proof.ajs ℝ q8 (RankCircuits.Cash.Proof.node q154 q152) q158
     have q160 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q155 q156 q159
     have q161 := Grains.Proof.pre_pos _ 500 _ q47 Grains.Proof.eps_pos
     have q162 := Grains.Proof.pos (⟨1, 0, 0⟩) _ (Grains.Proof.pre_pos _ 1 _ q46 q161) rfl
     have q163 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q147 q162 q160
     let q164 := RankCircuits.Cash.Proof.pre q6 1 RankCircuits.Cash.Proof.eps
     have q165 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q164 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q166 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q6) q165
     let q167 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q17
     have q168 := @RankCircuits.Cash.Proof.ajs ℝ q8 q167 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q164)
     have q169 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q4) q166 q168
     have q171 := Grains.Proof.pre_pos _ 1 _ q46 Grains.Proof.eps_pos
     have q172 := RankCircuits.Cash.Proof.preR q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q164)
     have q173 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q172 rfl
     have q174 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q17 RankCircuits.Cash.Proof.eps q17 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q17)
     have q175 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q174 (@Eq.refl Bool true)
     let q176 := RankCircuits.Cash.Proof.pre q5 1 q164
     have q177 := @RankCircuits.Cash.Proof.ajs ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q176) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 1 q17))
     have q178 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q173 q175 q177
     have q180 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q8 q164)
     have q181 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q180 rfl
     let q182 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q176
     have q183 := @RankCircuits.Cash.Proof.ajs ℝ q8 q182 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q184 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q5) (@RankCircuits.Cash.Proof.normAtom ℝ q8 q6) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q171 rfl) q181 q183
     have q185 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q105 rfl
     have q186 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q176) (@Eq.refl Bool true)
     have q187 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q182
     have q188 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q182 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q182 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q182) q185 q186 q187
     have q190 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q148) rfl
     have q191 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q5 q17 q148 _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q70 q17 _ q17 500 (@RankCircuits.Cash.Proof.epsR ℝ q8 q17))) rfl
     let q192 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q148
     let q193 := RankCircuits.Cash.Proof.pre q70 500 q17
     let q194 := RankCircuits.Cash.Proof.pre q5 1 q193
     have q195 := @RankCircuits.Cash.Proof.ajs ℝ q8 q192 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q194)
     have q196 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q190 q191 q195
     have q198 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q28 q54 q29
     have q199 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ q49 q31 q57 _ q10 (@RankCircuits.Cash.Proof.normNeg ℝ _ q49 q58 q57
       (@RankCircuits.Cash.Proof.normAtom ℝ q8 q49) q54) (@RankCircuits.Cash.Proof.aj ℝ _ q31 q57)) (@RankCircuits.Cash.Proof.both ℝ _ q31 q57 q15 q58 _ _ _ q12 q56 q29)) q198
     let q200 := Db.rkey p (Catalog.Fork.i f) - (s.mask.tag (Catalog.Fork.i f)).rate
     let q201 := |q200|
     let q202 := RankCircuits.Cash.Proof.pre q201 1 RankCircuits.Cash.Proof.eps
     let q203 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q202
     have q204 := @RankCircuits.Cash.Proof.aj ℝ q8 q203 (RankCircuits.Cash.Proof.node q31 q57)
     have q205 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q201) q199 q204
     have q206 := @And.right (0 ≤ |q200|) (q200 ≤ |q200| ∧ -q200 ≤ |q200| ∧ (|q200| = q200 ∨ |q200| = -q200)) (@RankCircuits.Cash.Rules.abs_rule ℝ q8 q200)
     have q207 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q205 (And.left (And.right q206))
     have q208 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q13) rfl
     have q209 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q17) rfl
     have q210 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q11) rfl
     have q211 := @RankCircuits.Cash.Proof.mulL ℝ _ q20 q15 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q167 q31 (RankCircuits.Cash.Proof.node q167 q31) q209 q210 (@RankCircuits.Cash.Proof.aj ℝ q8 q167 q31)
     have q212 := @RankCircuits.Cash.Proof.aj ℝ q8 q32 (RankCircuits.Cash.Proof.node q167 q31)
     have q213 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q208 q211 q212
     have q214 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q13) rfl
     have q215 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q17) rfl
     have q216 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q11) rfl
     have q217 := @RankCircuits.Cash.Proof.mulL ℝ _ q167 q31 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q20 q15 q21 q215 q216 (@RankCircuits.Cash.Proof.aj ℝ q8 q20 q15)
     have q218 := @RankCircuits.Cash.Proof.mulL ℝ _ q32 (RankCircuits.Cash.Proof.node q167 q31) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q14 q21 (RankCircuits.Cash.Proof.node q14 q21) q214 q217
       (@RankCircuits.Cash.Proof.aj ℝ q8 q14 q21)
     have q220 := @RankCircuits.Cash.Proof.left0 ℝ _ q31 q57 q15 RankCircuits.Cash.Proof.z q57 q12 (@RankCircuits.Cash.Proof.azl ℝ q8 q57)
     have q221 := @RankCircuits.Cash.Proof.right1 ℝ _ q20 q15 (RankCircuits.Cash.Proof.node q31 q57) q57 (RankCircuits.Cash.Proof.node q20 q57) q220 (@RankCircuits.Cash.Proof.aj ℝ q8 q20 q57)
     have q222 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q14 q203) (RankCircuits.Cash.Proof.node q20 q57)
     have q223 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q8 q203 q14) q221 q222
     have q225 := RankCircuits.Cash.Proof.preR q70 _ _ _ 500 (@RankCircuits.Cash.Proof.epsR ℝ q8 q13)
     have q226 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q225 rfl
     have q227 := @RankCircuits.Cash.Proof.preR ℝ _ q70 q202 RankCircuits.Cash.Proof.eps q202 500 (@RankCircuits.Cash.Proof.epsR ℝ q8 q202)
     have q228 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q227 (@Eq.refl Bool true)
     let q229 := RankCircuits.Cash.Proof.pre q70 500 q13
     let q230 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q229
     let q231 := RankCircuits.Cash.Proof.pre q70 500 q202
     let q232 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q231
     have q233 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q226 q228 (@RankCircuits.Cash.Proof.ajs ℝ q8 q230 q232)
     have q234 := RankCircuits.Cash.Proof.preR q70 _ _ _ 500 (@RankCircuits.Cash.Proof.epsR ℝ q8 q17)
     have q235 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q234 rfl
     have q236 := RankCircuits.Cash.Proof.preR q70 _ _ _ 500 (@RankCircuits.Cash.Proof.epsR ℝ q8 q53)
     have q237 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q236 rfl
     let q238 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q193
     let q239 := RankCircuits.Cash.Proof.pre q70 500 q53
     let q240 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q239
     have q241 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q235 q237 (@RankCircuits.Cash.Proof.aj ℝ q8 q238 q240)
     let q242 := RankCircuits.Cash.Proof.node q238 q240
     have q243 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q232 q230) q242
     have q244 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q233 q241 q243
     let q246 := q70 ^ 500
     let q247 := RankCircuits.Cash.Proof.pre q246⁻¹ 1 RankCircuits.Cash.Proof.eps
     have q248 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q247) (@Eq.refl Bool true)
     have q249 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q8) (@RankCircuits.Cash.Proof.normAtom ℝ q8 (q246⁻¹)) q248
     have q250 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q8 1 q246) q249
     have q251 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q202 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q252 := @RankCircuits.Cash.Proof.normNeg ℝ _ q201 q203 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q202) (@RankCircuits.Cash.Proof.normAtom ℝ q8 q201) q251
     have q253 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q247) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q202)
     have q254 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q250 q252 q253
     have q255 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q254 ei
     have q256 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q227 rfl
     have q257 := @RankCircuits.Cash.Proof.preR ℝ _ q70 q247 RankCircuits.Cash.Proof.eps q247 500 (@RankCircuits.Cash.Proof.epsR ℝ q8 q247)
     have q258 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q257 (@Eq.refl Bool true)
     let q259 := RankCircuits.Cash.Proof.pre q70 500 q247
     let q260 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q259
     have q261 := @RankCircuits.Cash.Proof.aj ℝ q8 q260 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q231)
     have q262 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q258 q256 q261
     have q263 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q255 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q161 rfl) q262
     have q264 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q70 _ _ _ 7 7 q105) rfl
     have q265 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q70 _ _ _ 6 1 q105) rfl
     have q266 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q111 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q70) q265
     have q267 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q266 q264
     have q268 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q70 _ _ _ 14 1 q105) rfl
     have q269 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q267 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q70) q268
     have q270 := RankCircuits.Cash.Proof.preB q70 _ _ _ 15 15 q105
     have q271 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q270 rfl
     have q272 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q269 q271
     have q273 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q70 _ _ _ 30 1 q105) rfl
     have q274 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q272 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q70) q273
     have q275 := RankCircuits.Cash.Proof.preB q70 _ _ _ 31 31 q105
     have q276 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q275 rfl
     have q277 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q274 q276
     have q278 := RankCircuits.Cash.Proof.preB q70 _ _ _ 62 62 q105
     have q279 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q278 rfl
     have q280 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q277 q279
     have q281 := RankCircuits.Cash.Proof.preB q70 _ _ _ 124 1 q105
     have q282 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q281 rfl
     have q283 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q280 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q70) q282
     have q284 := RankCircuits.Cash.Proof.preB q70 _ _ _ 125 125 q105
     have q285 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q284 rfl
     have q286 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q283 q285
     have q287 := RankCircuits.Cash.Proof.preB q70 _ _ _ 250 250 q105
     have q288 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q287 rfl
     have q289 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q286 q288
     have q290 := RankCircuits.Cash.Proof.preL q70 _ _ _ 500 (@RankCircuits.Cash.Proof.epsL ℝ q8 q247)
     have q291 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q290 rfl
     have q292 := @RankCircuits.Cash.Proof.ajs ℝ q8 q260 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     let q293 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q148
     have q294 := Grains.Proof.invert q246 q293 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q247) q260 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q260) q289
       (@RankCircuits.Cash.Proof.normAtom ℝ q8 (q246⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q161 rfl) q291 q292
     have q295 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q259) (@Eq.refl Bool true)
     have q296 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q259)
     have q297 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q136 q295 q296
     have q298 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q263 (RankCircuits.Cash.Proof.heqMul _ _ _ q294 q297) (@RankCircuits.Cash.Proof.left0 ℝ _ q260 _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q260 _ _
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q259 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q299 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q230
     have q300 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q231 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q301 := @RankCircuits.Cash.Proof.left0 ℝ _ q232 q230 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q231) RankCircuits.Cash.Proof.z q230 q300 (@RankCircuits.Cash.Proof.azl ℝ q8 q230)
     have q302 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q301 q299
     have q303 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q230) q242
     have q304 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q302 q303
     let q306 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
     have q307 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q306) rfl
     have q308 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q229 RankCircuits.Cash.Proof.eps q229 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q229)
     have q309 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q308 (@Eq.refl Bool true)
     let q310 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q306
     let q311 := RankCircuits.Cash.Proof.pre q5 1 q229
     let q312 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q311
     have q313 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q307 q309 (@RankCircuits.Cash.Proof.ajs ℝ q8 q310 q312)
     have q314 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q193 RankCircuits.Cash.Proof.eps q193 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q193)
     have q315 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q314 (@Eq.refl Bool true)
     have q316 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q239 RankCircuits.Cash.Proof.eps q239 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q239)
     have q317 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q316 (@Eq.refl Bool true)
     let q318 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q194
     let q319 := RankCircuits.Cash.Proof.pre q5 1 q239
     let q320 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q319
     have q321 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q315 q317 (@RankCircuits.Cash.Proof.aj ℝ q8 q318 q320)
     have q322 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q313 q321 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q324 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q194 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q325 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q194) q192 q318 RankCircuits.Cash.Proof.z q192 q324 (@RankCircuits.Cash.Proof.azl ℝ q8 q192)
     have q326 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q325 (@RankCircuits.Cash.Proof.aj ℝ q8 q192 q320)
     have q327 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q192 q320) (RankCircuits.Cash.Proof.node q312 q310)
     have q328 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q326 q327
     have q330 := RankCircuits.Cash.Proof.preB q70 _ _ _ 500 400 q105
     have q331 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q330 rfl
     have q332 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q5 q239 q134 _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q70 q53 _ q53 500 400
       (@RankCircuits.Cash.Proof.epsR ℝ q8 q53))) rfl
     let q333 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q70 900 RankCircuits.Cash.Proof.eps)
     let q334 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q157
     have q335 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q331 q332 (@RankCircuits.Cash.Proof.aj ℝ q8 q333 q334)
     have q336 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q5 q229 q134 _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q70 q13 _ q13 500 400
       (@RankCircuits.Cash.Proof.epsR ℝ q8 q13))) rfl
     have q337 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q8 q134)
     have q338 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q337 rfl
     let q339 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q153
     let q340 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 1 q134)
     have q341 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q336 q338 (@RankCircuits.Cash.Proof.aj ℝ q8 q339 q340)
     have q342 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q335 q341 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q345 := RankCircuits.Cash.Proof.preB q70 _ _ _ 400 500 q105
     have q346 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q345 rfl
     have q347 := RankCircuits.Cash.Proof.preR q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q134)
     have q348 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q347 rfl
     have q349 := RankCircuits.Cash.Proof.preB q70 _ _ _ 400 100 q105
     have q350 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q5 _ _ _ 1 q349) rfl
     have q351 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q348 q350 (@RankCircuits.Cash.Proof.aj ℝ q8 q340 q152)
     have q352 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q346 q351 (@RankCircuits.Cash.Proof.aj ℝ _ q333 _)
     have q354 := Grains.Proof.step _ _ _ q46 (@Grains.Proof.head q5 q70 1000000 _ (@Grains.Proof.tail _ q5 64 _ q45)) 100 500 _ 400 _ _ (Grains.Proof.nil q70) rfl
     have q355 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q43 q44) (Grains.Proof.head _ _ _ _ q45) 1 0 _ 399999999 (RankCircuits.Cash.Proof.pre q70 100 RankCircuits.Cash.Proof.eps) q148 q354 rfl
     let q356 := RankCircuits.Cash.Proof.pre q5 1 (RankCircuits.Cash.Proof.pre q70 100 RankCircuits.Cash.Proof.eps)
     have q357 := Grains.Proof.step _ _ _ q43 q44 0 0 _ 25599999936 q356 q148 q355 rfl
     have q358 := Grains.Proof.step _ _ _ q42 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 819199997952 q356 q148 q357 rfl
     have q359 := Grains.Proof.step _ _ _ q41 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 26214399934464 q356 q148 q358 rfl
     have q360 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q40 0 0 _ 26214399934464 q356 q148 q359 rfl
     have q361 := Grains.Proof.repay 1000000 26214399934464 13 q356 q148 (RankCircuits.Cash.Proof.node q293 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q356))
       (Grains.Proof.b_one 1000000 rfl) q360 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ q293)
     have q362 := @RankCircuits.Cash.Proof.hpos ℝ q8 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
     have q363 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q148) rfl
     have q364 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q356) rfl
     let q365 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q148
     let q366 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q356
     have q367 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q363 q364 (@RankCircuits.Cash.Proof.aj ℝ q8 q365 q366)
     have q368 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q361 q362 q367
     have q369 := Grains.Proof.step _ _ _ q46 (@Grains.Proof.head q5 q70 1000000 _ (@Grains.Proof.tail _ q5 64 _ q45)) 0 500 _ 500 _ _ (Grains.Proof.nil q70) rfl
     have q370 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q43 q44) (Grains.Proof.head _ _ _ _ q45) 1 0 _ 499999999 RankCircuits.Cash.Proof.eps q148 q369 rfl
     have q371 := Grains.Proof.step _ _ _ q43 q44 0 0 _ 31999999936 q306 q148 q370 rfl
     have q372 := Grains.Proof.step _ _ _ q42 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 1023999997952 q306 q148 q371 rfl
     have q373 := Grains.Proof.step _ _ _ q41 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 32767999934464 q306 q148 q372 rfl
     have q374 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q40 0 0 _ 32767999934464 q306 q148 q373 rfl
     have q375 := Grains.Proof.repay 1000000 32767999934464 13 q306 q148 (RankCircuits.Cash.Proof.node q293 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q306))
       (Grains.Proof.b_one 1000000 rfl) q374 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ q293)
     have q376 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q306) rfl
     let q377 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q306
     have q378 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q363 q376 (@RankCircuits.Cash.Proof.aj ℝ q8 q365 q377)
     have q379 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q375 q362 q378
     have q380 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q148 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
     let q381 := RankCircuits.Cash.Proof.node q377 q366
     have q382 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q148) q381
     have q383 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q380 (@RankCircuits.Cash.Proof.ajs ℝ q8 q366 q377) q382
     have q384 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q368 q379 q383
     have q385 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q161 rfl
     have q386 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q148 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
     have q387 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q386 (@RankCircuits.Cash.Proof.aj ℝ q8 q293 q381)
     have q388 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q384 q385 q387
     have q392 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q201) (@RankCircuits.Cash.Proof.normNeg ℝ _ q200 _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ q49 q31 q57 _ q10
       (@RankCircuits.Cash.Proof.normNeg ℝ _ q49 q58 q57 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q49) q54) (@RankCircuits.Cash.Proof.aj ℝ _ q31 q57)) (@RankCircuits.Cash.Proof.both ℝ _ q31 q57 q15 q58 _ _ _ q12 q56 q29))
       (@RankCircuits.Cash.Proof.aj ℝ _ q203 _)
     have q393 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q392 (And.left q206)
     have q394 := @RankCircuits.Cash.Proof.left0 ℝ _ q15 q58 q31 RankCircuits.Cash.Proof.z q58 q28 (@RankCircuits.Cash.Proof.azl ℝ q8 q58)
     have q395 := @RankCircuits.Cash.Proof.right1 ℝ _ q20 q31 (RankCircuits.Cash.Proof.node q15 q58) q58 (RankCircuits.Cash.Proof.node q20 q58) q394 (@RankCircuits.Cash.Proof.aj ℝ q8 q20 q58)
     have q396 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q32 q203) (RankCircuits.Cash.Proof.node q20 q58)
     have q397 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q8 q203 q32) q395 q396
     have q399 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q225 rfl
     let q400 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q229
     have q401 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q399 q228 (@RankCircuits.Cash.Proof.ajs ℝ q8 q400 q232)
     have q402 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q236 rfl
     let q403 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q239
     have q404 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q235 q402 (@RankCircuits.Cash.Proof.aj ℝ q8 q238 q403)
     let q405 := RankCircuits.Cash.Proof.node q238 q403
     have q406 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q232 q400) q405
     have q407 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q401 q404 q406
     have q409 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q400
     have q410 := @RankCircuits.Cash.Proof.left0 ℝ _ q232 q400 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q231) RankCircuits.Cash.Proof.z q400 q300 (@RankCircuits.Cash.Proof.azl ℝ q8 q400)
     have q411 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q410 q409
     have q412 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q400) q405
     have q413 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q411 q412
     have q415 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q308 rfl
     let q416 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q311
     have q417 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q307 q415 (@RankCircuits.Cash.Proof.ajs ℝ q8 q310 q416)
     have q418 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q316 rfl
     let q419 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q319
     have q420 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q315 q418 (@RankCircuits.Cash.Proof.aj ℝ q8 q318 q419)
     have q421 := @RankCircuits.Cash.Proof.ajs ℝ q8 (RankCircuits.Cash.Proof.node q416 q310) (RankCircuits.Cash.Proof.node q318 q419)
     have q422 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q417 q420 q421
     have q425 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q5 q239 q134 _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q70 q53 _ q53 500 400
       (@RankCircuits.Cash.Proof.epsR ℝ q8 q53))) rfl
     have q426 := @RankCircuits.Cash.Proof.mulL ℝ _ q192 q419 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q134) q333 q158 (RankCircuits.Cash.Proof.node q333 q158) q331 q425 (@RankCircuits.Cash.Proof.aj ℝ q8 q333 q158)
     have q427 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q5 q229 q134 _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q70 q13 _ q13 500 400
       (@RankCircuits.Cash.Proof.epsR ℝ q8 q13))) rfl
     have q428 := @RankCircuits.Cash.Proof.mulL ℝ _ q416 q310 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q134) q154 q340 (RankCircuits.Cash.Proof.node q154 q340) q427 q338 (@RankCircuits.Cash.Proof.aj ℝ q8 q154 q340)
     have q429 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q426 q428 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q431 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q62 q61 q64 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q62) (RankCircuits.Cash.Proof.normNeg _ _ _ q51 q55)
       (@RankCircuits.Cash.Proof.right0 ℝ _ q14 q57 q64 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q64 q14) (@RankCircuits.Cash.Proof.aj ℝ _ _ q57))) (And.left q68)
     have q432 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q80 rfl
     have q433 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q71 rfl
     let q434 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q75
     have q435 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q433 q74 (@RankCircuits.Cash.Proof.aj ℝ q8 q434 q78)
     let q436 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q82
     have q437 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q434 q78) q436
     have q438 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q435 q432 q437
     have q439 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q431 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q48 rfl) q438
     have q440 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q434
     have q441 := @RankCircuits.Cash.Proof.left1 ℝ _ q434 q78 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q77) RankCircuits.Cash.Proof.z q434 q142 (@RankCircuits.Cash.Proof.azr ℝ q8 q434)
     have q442 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q441 q440
     have q443 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q434) q436
     have q444 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q442 q443
     have q445 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q439 q140 q444
     have q446 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q5 q75 q148 _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q70 q13 _ q13 400 500
       (@RankCircuits.Cash.Proof.epsR ℝ q8 q13))) rfl
     have q447 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q434 q152 q152 q339 (RankCircuits.Cash.Proof.node q339 q152) q150 q446 (@RankCircuits.Cash.Proof.ajs ℝ q8 q152 q339)
     have q448 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q5 q82 q148 _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q70 q53 _ q53 400 500
       (@RankCircuits.Cash.Proof.epsR ℝ q8 q53))) rfl
     have q449 := @RankCircuits.Cash.Proof.ajs ℝ q8 (RankCircuits.Cash.Proof.node q339 q152) q334
     have q450 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q447 q448 q449
     have q451 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q445 q162 q450
     have q457 := fun (q1 : ¬q4 ≤ q6) => have q170 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q169 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q179 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q170
       (Grains.Proof.pos (⟨1, 0, 0⟩) _ q171 rfl) q178 :); have q189 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q179 (RankCircuits.Cash.Proof.heqMul _ _ _ q184 q188)
       (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q182 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q176 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) :);
       have q197 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q189 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q161 rfl) q196 :); have q390 := (fun (q39 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq
       (RankCircuits.Cash.Proof.node q14 q21)) => have q219 := (RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q39 q213) q218 :); have q224 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q207 q219 q223 :);
       have q245 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q224 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q161 rfl) q244 :);
       have q305 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q245 q298 q304 :); have q323 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q305
       (Grains.Proof.pos (⟨1, 0, 0⟩) _ q171 rfl) q322 :); have q329 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q197 q323 q328 :);
       have q343 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q329 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q48 rfl) q342 :);
       have q344 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q163 q343 (@RankCircuits.Cash.Proof.both ℝ _ q158 _ _ _ q333 _ _
       (@RankCircuits.Cash.Proof.right1 ℝ _ q333 q334 q158 _ q333 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q157 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q333)) (@RankCircuits.Cash.Proof.both ℝ _ q154 q152 q339 q340 _ _ _
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q153 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.ajs ℝ _ q152 q340) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q333 _)) :);
       have q353 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q48 rfl) q344 q352 :); have q389 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q353 q388
       (@RankCircuits.Cash.Proof.both ℝ _ q192 _ q293 q381 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q148 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.both ℝ _ q310 _ q377 q366 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q306 _ _
       (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q356 _ _ (@Eq.refl Bool true)) q29) q29) :); (RankCircuits.Cash.Proof.hfalse q389 :) :); have q455 := (fun
       (q391 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q32 q33)) => have q398 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q393 q391 q397 :);
       have q408 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q398 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q161 rfl) q407 :);
       have q414 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q408 q298 q413 :); have q423 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q414
       (Grains.Proof.pos (⟨1, 0, 0⟩) _ q171 rfl) q422 :); have q424 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q197 q423 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
       (@RankCircuits.Cash.Proof.right0 ℝ _ q318 q419 _ q192 _ q325 (@RankCircuits.Cash.Proof.aj ℝ _ q192 q419)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
       have q430 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q424 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q48 rfl) q429 :);
       have q452 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q430 q451 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q334 _ q333 _ _
       (@RankCircuits.Cash.Proof.left1 ℝ _ q333 q158 q334 _ q333 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q157 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q333)) (@RankCircuits.Cash.Proof.both ℝ _ q154 q340 q339 q152 _ _ _
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q153 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.aj ℝ q8 q340 q152) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q333 _)) :);
       have q453 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q48 rfl) q452 q352 :); have q454 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q453 q388
       (@RankCircuits.Cash.Proof.both ℝ _ q192 _ q293 q381 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q148 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.both ℝ _ q310 _ q377 q366 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q306 _ _
       (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q356 _ _ (@Eq.refl Bool true)) q29) q29) :); (RankCircuits.Cash.Proof.hfalse q454 :) :); (Or.elim (Or.imp q25 q37 (And.right (And.right q38))) q390 q455 :)
     exact Classical.byContradiction q457)
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 := SlotList.total (Catalog.Fork.src f) (Db.rkey p)
     let q3 := q2 - Db.rkey p (Catalog.Fork.k f) - Db.rkey p (Catalog.Fork.i f)
     let q4 := |q3|
     let q5 : ℝ := Nat.cast P.s.M
     let q6 := q5⁻¹
     let q8 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q9 := |q3|
     have q10 := @RankCircuits.Cash.Proof.normAtom ℝ q8 (Db.rkey p (Catalog.Fork.k f))
     let q11 := RankCircuits.Cash.Proof.pre (Db.rkey p (Catalog.Fork.k f)) 1 RankCircuits.Cash.Proof.eps
     have q12 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q13 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
     let q14 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q13
     let q15 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q11
     have q16 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q10 q12) (@RankCircuits.Cash.Proof.ajs ℝ q8 q14 q15)
     have q17 := @RankCircuits.Cash.Proof.normAtom ℝ q8 (Db.rkey p (Catalog.Fork.i f))
     let q18 := RankCircuits.Cash.Proof.pre (Db.rkey p (Catalog.Fork.i f)) 1 RankCircuits.Cash.Proof.eps
     have q19 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q20 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q18
     let q21 := RankCircuits.Cash.Proof.node q20 q15
     have q22 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q8 q15 q20) (@RankCircuits.Cash.Proof.aj ℝ q8 q21 q14)
     have q23 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q16 (RankCircuits.Cash.Proof.normNeg _ _ _ q17 q19) q22
     let q24 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
     have q25 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q26 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q4) q25
     let q27 := RankCircuits.Cash.Proof.node q21 q14
     let q28 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q24
     have q29 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q23 q26 (@RankCircuits.Cash.Proof.aj ℝ q8 q27 q28)
     have q31 := fun (q7 : q9 = q3) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q29 q7
     have q33 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q34 := @RankCircuits.Cash.Proof.azl ℝ q8 RankCircuits.Cash.Proof.z
     have q35 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q36 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q37 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q35 q36 q34
     have q38 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q37 q33 q34
     have q39 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q23 q38) q26 (@RankCircuits.Cash.Proof.aj ℝ _ _ q28)
     have q41 := fun (q32 : q9 = -q3) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q39 q32
     have q42 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q8 q3)
     let q44 := RankCircuits.Cash.Proof.node q27 q28
     have q45 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
     have q46 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q45
     have q47 := Grains.Proof.lower _ _ _ q46 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
     have q48 := Grains.Proof.lower _ _ _ q47 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q49 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q50 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q51 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q48 q49) (Grains.Proof.head _ _ _ _ q50)
     have q52 := Grains.Proof.lower _ _ _ q51 (@Grains.Proof.head q5 _ 1000000 _ (@Grains.Proof.tail _ q5 64 _ q50))
     have q53 := Grains.Proof.pre_pos _ 500 _ q52 Grains.Proof.eps_pos
     have q54 := Grains.Proof.pre_pos _ 400 _ q52 Grains.Proof.eps_pos
     let q55 := (s.mask.tag (Catalog.Fork.k f)).rate
     let q56 := wr (Mask.portfolio s.mask (Catalog.Fork.input f))
     let q57 := Db.proj x.w.q (Mask.portfolio s.mask (Catalog.Fork.input f))
     let q58 := RankCircuits.Cash.Proof.pre q57 1 RankCircuits.Cash.Proof.eps
     have q59 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q60 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q57) q59
     let q61 := RankCircuits.Cash.Proof.pre q56 1 RankCircuits.Cash.Proof.eps
     let q62 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q61
     let q63 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q58
     have q64 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q56) q60 (@RankCircuits.Cash.Proof.ajs ℝ q8 q62 q63)
     have q65 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q66 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q61 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q67 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q58
     let q68 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q61
     have q69 := @RankCircuits.Cash.Proof.both ℝ _ q63 q62 q67 q68 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q65 q66 q34
     have q70 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q55) (RankCircuits.Cash.Proof.normNeg _ _ _ q64 q69) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q71 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q61 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q72 := @RankCircuits.Cash.Proof.both ℝ _ q67 q68 q63 q62 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q59 q71 q34
     let q73 := RankCircuits.Cash.Proof.pre q55 1 RankCircuits.Cash.Proof.eps
     have q74 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q73 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q75 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q72 q74 q34
     have q76 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q73 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q77 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q73
     let q78 := RankCircuits.Cash.Proof.node q67 q68
     let q79 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q73
     have q80 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q63 q62) q77 q78 q79 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q69 q76 q34
     have q81 := RankCircuits.Cash.Proof.normNeg _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q70 q75) q80
     let q82 := (s.mask.tag (Catalog.Fork.child f false)).rate - (q56 - q57)
     let q83 := |q82|
     let q84 := RankCircuits.Cash.Proof.pre q83 1 RankCircuits.Cash.Proof.eps
     let q85 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q84
     have q86 := @RankCircuits.Cash.Proof.aj ℝ q8 q78 (RankCircuits.Cash.Proof.node q79 q85)
     have q87 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q8 q85 q79) q86
     have q88 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q83) q81 q87
     let q89 := |q82|
     let q90 := -q82
     have q91 := @And.right (0 ≤ q89) (q82 ≤ q89 ∧ q90 ≤ q89 ∧ (q89 = q82 ∨ q89 = q90)) (@RankCircuits.Cash.Rules.abs_rule ℝ q8 q82)
     have q92 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q88 (And.left (And.right q91))
     let q93 : ℝ := Nat.cast (Scale.T P.s)
     have q94 := @RankCircuits.Cash.Proof.preR ℝ _ q93 q58 RankCircuits.Cash.Proof.eps q58 400 (@RankCircuits.Cash.Proof.epsR ℝ q8 q58)
     have q95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q94 (@Eq.refl Bool true)
     have q96 := @RankCircuits.Cash.Proof.preR ℝ _ q93 q61 RankCircuits.Cash.Proof.eps q61 400 (@RankCircuits.Cash.Proof.epsR ℝ q8 q61)
     have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q96 (@Eq.refl Bool true)
     let q98 := RankCircuits.Cash.Proof.pre q93 400 q58
     let q99 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q98
     let q100 := RankCircuits.Cash.Proof.pre q93 400 q61
     let q101 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q100
     have q102 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q95 q97 (@RankCircuits.Cash.Proof.ajs ℝ q8 q99 q101)
     have q103 := @RankCircuits.Cash.Proof.preR ℝ _ q93 q73 RankCircuits.Cash.Proof.eps q73 400 (@RankCircuits.Cash.Proof.epsR ℝ q8 q73)
     have q104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q103 (@Eq.refl Bool true)
     have q105 := @RankCircuits.Cash.Proof.preR ℝ _ q93 q84 RankCircuits.Cash.Proof.eps q84 400 (@RankCircuits.Cash.Proof.epsR ℝ q8 q84)
     have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q105 (@Eq.refl Bool true)
     let q107 := RankCircuits.Cash.Proof.pre q93 400 q73
     let q108 := RankCircuits.Cash.Proof.pre q93 400 q84
     let q109 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q108
     have q110 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q107) q109
     have q111 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q104 q106 q110
     have q112 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q102 q111 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q113 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q92 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q54 rfl) q112
     let q114 := q93 ^ 400
     let q115 := RankCircuits.Cash.Proof.pre q114⁻¹ 1 RankCircuits.Cash.Proof.eps
     have q116 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q115) (@Eq.refl Bool true)
     have q117 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q8) (@RankCircuits.Cash.Proof.normAtom ℝ q8 (q114⁻¹)) q116
     have q118 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q8 1 q114) q117
     have q119 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q120 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q84
     have q121 := @RankCircuits.Cash.Proof.normNeg ℝ _ q83 q85 q120 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q83) q119
     let q122 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q115
     have q123 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q118 q121 (@RankCircuits.Cash.Proof.ajs ℝ q8 q122 q120)
     have q124 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q123 kr
     have q125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q105 rfl
     have q126 := @RankCircuits.Cash.Proof.preR ℝ _ q93 q115 RankCircuits.Cash.Proof.eps q115 400 (@RankCircuits.Cash.Proof.epsR ℝ q8 q115)
     have q127 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q126 (@Eq.refl Bool true)
     let q128 := RankCircuits.Cash.Proof.pre q93 400 q115
     let q129 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q128
     have q130 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q108) q129
     have q131 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q125 q127 q130
     have q132 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q124 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q54 rfl) q131
     have q133 := @RankCircuits.Cash.Proof.epsL ℝ q8 RankCircuits.Cash.Proof.eps
     have q134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q93 _ _ _ 1 1 q133) rfl
     have q135 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q93 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q93)) q134
     have q136 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q93 _ _ _ 2 1 q133) rfl
     have q137 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q135 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q93) q136
     have q138 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q93 _ _ _ 3 3 q133) rfl
     have q139 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q137 q138
     have q140 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q93 _ _ _ 6 6 q133) rfl
     have q141 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q139 q140
     have q142 := RankCircuits.Cash.Proof.preB q93 _ _ _ 12 12 q133
     have q143 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q142 rfl
     have q144 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q141 q143
     have q145 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q93 _ _ _ 24 1 q133) rfl
     have q146 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q144 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q93) q145
     have q147 := RankCircuits.Cash.Proof.preB q93 _ _ _ 25 25 q133
     have q148 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q147 rfl
     have q149 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q146 q148
     have q150 := RankCircuits.Cash.Proof.preB q93 _ _ _ 50 50 q133
     have q151 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q150 rfl
     have q152 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q149 q151
     have q153 := RankCircuits.Cash.Proof.preB q93 _ _ _ 100 100 q133
     have q154 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q153 rfl
     have q155 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q152 q154
     have q156 := RankCircuits.Cash.Proof.preB q93 _ _ _ 200 200 q133
     have q157 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q156 rfl
     have q158 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q155 q157
     have q159 := RankCircuits.Cash.Proof.preL q93 _ _ _ 400 (@RankCircuits.Cash.Proof.epsL ℝ q8 q115)
     have q160 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q159 rfl
     have q161 := @RankCircuits.Cash.Proof.ajs ℝ q8 q129 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     let q162 := RankCircuits.Cash.Proof.pre q93 400 RankCircuits.Cash.Proof.eps
     let q163 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q162
     have q164 := Grains.Proof.invert q114 q163 q122 q129 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q129) q158 (@RankCircuits.Cash.Proof.normAtom ℝ q8 (q114⁻¹)) (Grains.Proof.pos
       (⟨1, 0, 0⟩) _ q54 rfl) q160 q161
     have q165 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q133 rfl
     have q166 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q128) (@Eq.refl Bool true)
     have q167 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q128)
     have q168 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q165 q166 q167
     have q169 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q132 (RankCircuits.Cash.Proof.heqMul _ _ _ q164 q168) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ q129 _ _ _
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q128 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q170 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q113 q169 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       (@RankCircuits.Cash.Proof.left1 ℝ _ _ q109 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q108 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q171 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q5 q100 _ _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q93 q61 _ q61 400 500
       (@RankCircuits.Cash.Proof.epsR ℝ q8 q61))) rfl
     have q172 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q5 q98 _ _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q93 q58 _ q58 400 500
       (@RankCircuits.Cash.Proof.epsR ℝ q8 q58))) rfl
     let q173 := RankCircuits.Cash.Proof.pre q93 900 q61
     let q174 := RankCircuits.Cash.Proof.pre q5 1 q173
     let q175 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q174
     let q176 := RankCircuits.Cash.Proof.pre q93 900 q58
     let q177 := RankCircuits.Cash.Proof.pre q5 1 q176
     let q178 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q177
     have q179 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q171 q172 (@RankCircuits.Cash.Proof.ajs ℝ q8 q175 q178)
     let q180 := RankCircuits.Cash.Proof.pre q93 500 RankCircuits.Cash.Proof.eps
     let q181 := RankCircuits.Cash.Proof.pre q5 1 q180
     have q182 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q181) (@Eq.refl Bool true)
     let q183 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q181
     let q184 := RankCircuits.Cash.Proof.node q178 q175
     have q185 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q182 q179 (@RankCircuits.Cash.Proof.ajs ℝ q8 q183 q184)
     have q186 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q5 q107 q180 _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q93 q73 _ q73 400 500
       (@RankCircuits.Cash.Proof.epsR ℝ q8 q73))) rfl
     let q187 := RankCircuits.Cash.Proof.pre q93 900 q73
     let q188 := RankCircuits.Cash.Proof.pre q5 1 q187
     let q189 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q188
     have q190 := @RankCircuits.Cash.Proof.ajs ℝ q8 (RankCircuits.Cash.Proof.node q184 q183) q189
     have q191 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q185 q186 q190
     have q192 := Grains.Proof.pos (⟨1, 0, 0⟩) _ (Grains.Proof.pre_pos _ 1 _ q51 q53) rfl
     have q193 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q170 q192 q191
     let q194 := (s.mask.tag (Catalog.Fork.i f)).rate
     have q195 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q194) q60 (@RankCircuits.Cash.Proof.ajs ℝ _ _ q63)
     let q196 := RankCircuits.Cash.Proof.pre q194 1 RankCircuits.Cash.Proof.eps
     have q197 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q196 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q198 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q65 q197 q34
     have q199 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q196 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q200 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q196
     let q201 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q196
     have q202 := @RankCircuits.Cash.Proof.both ℝ _ q67 q200 q63 q201 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q59 q199 q34
     have q203 := RankCircuits.Cash.Proof.normNeg _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q195 q198) q202
     let q204 := (s.mask.tag (Catalog.Fork.child f true)).rate - q57
     let q205 := |q204|
     let q206 := RankCircuits.Cash.Proof.pre q205 1 RankCircuits.Cash.Proof.eps
     let q207 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q206
     have q208 := @RankCircuits.Cash.Proof.aj ℝ q8 q63 (RankCircuits.Cash.Proof.node q201 q207)
     have q209 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q8 q207 q201) q208
     have q210 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q205) q203 q209
     let q211 := |q204|
     let q212 := -q204
     have q213 := @And.right (0 ≤ q211) (q204 ≤ q211 ∧ q212 ≤ q211 ∧ (q211 = q204 ∨ q211 = q212)) (@RankCircuits.Cash.Rules.abs_rule ℝ q8 q204)
     have q214 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q210 (And.left (And.right q213))
     have q215 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q94 rfl
     have q216 := @RankCircuits.Cash.Proof.preR ℝ _ q93 q196 RankCircuits.Cash.Proof.eps q196 400 (@RankCircuits.Cash.Proof.epsR ℝ q8 q196)
     have q217 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q216 (@Eq.refl Bool true)
     have q218 := @RankCircuits.Cash.Proof.preR ℝ _ q93 q206 RankCircuits.Cash.Proof.eps q206 400 (@RankCircuits.Cash.Proof.epsR ℝ q8 q206)
     have q219 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q218 (@Eq.refl Bool true)
     let q220 := RankCircuits.Cash.Proof.pre q93 400 q196
     let q221 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q220
     let q222 := RankCircuits.Cash.Proof.pre q93 400 q206
     let q223 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q222
     have q224 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q217 q219 (@RankCircuits.Cash.Proof.aj ℝ q8 q221 q223)
     let q225 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q98
     have q226 := @RankCircuits.Cash.Proof.aj ℝ q8 q225 (RankCircuits.Cash.Proof.node q221 q223)
     have q227 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q215 q224 q226
     have q228 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q214 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q54 rfl) q227
     have q229 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q206 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q230 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q206
     have q231 := @RankCircuits.Cash.Proof.normNeg ℝ _ q205 q207 q230 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q205) q229
     have q232 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q118 q231 (@RankCircuits.Cash.Proof.ajs ℝ q8 q122 q230)
     have q233 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q232 ir
     have q234 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q218 rfl
     have q235 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q222) q129
     have q236 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q234 q127 q235
     have q237 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q233 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q54 rfl) q236
     have q238 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q237 (RankCircuits.Cash.Proof.heqMul _ _ _ q164 q168) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ q129 _ _ _
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q128 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q239 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q228 q238 (@RankCircuits.Cash.Proof.both ℝ _ q225 _ _ _ _ q221 _ (@RankCircuits.Cash.Proof.ajs ℝ _ q225 _)
       (@RankCircuits.Cash.Proof.left1 ℝ _ q221 q223 _ _ q221 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q222 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q221)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q221))
     have q240 := RankCircuits.Cash.Proof.preB q93 _ _ _ 400 500 (@RankCircuits.Cash.Proof.epsR ℝ q8 q58)
     have q241 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q5 _ _ _ 1 q240) rfl
     let q242 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q177
     have q243 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q182 q241 (@RankCircuits.Cash.Proof.ajs ℝ q8 q183 q242)
     have q244 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q5 q220 q180 _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q93 q196 _ q196 400 500
       (@RankCircuits.Cash.Proof.epsR ℝ q8 q196))) rfl
     let q245 := RankCircuits.Cash.Proof.pre q5 1 (RankCircuits.Cash.Proof.pre q93 900 q196)
     let q246 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q245
     have q247 := @RankCircuits.Cash.Proof.ajs ℝ q8 (RankCircuits.Cash.Proof.node q242 q183) q246
     have q248 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q243 q244 q247
     have q249 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q239 q192 q248
     let q250 := RankCircuits.Cash.Proof.pre q6 1 RankCircuits.Cash.Proof.eps
     have q251 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q250 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q252 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q6) q251
     let q253 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q24
     have q254 := @RankCircuits.Cash.Proof.ajs ℝ q8 q253 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q250)
     have q255 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q4) q252 q254
     have q257 := Grains.Proof.pre_pos _ 1 _ q51 Grains.Proof.eps_pos
     have q258 := RankCircuits.Cash.Proof.preR q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q250)
     have q259 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q258 rfl
     have q260 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q24 RankCircuits.Cash.Proof.eps q24 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q24)
     have q261 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q260 (@Eq.refl Bool true)
     let q262 := RankCircuits.Cash.Proof.pre q5 1 q250
     have q263 := @RankCircuits.Cash.Proof.ajs ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q262) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 1 q24))
     have q264 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q259 q261 q263
     have q266 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q8 q250)
     have q267 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q266 rfl
     let q268 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q262
     have q269 := @RankCircuits.Cash.Proof.ajs ℝ q8 q268 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q270 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q5) (@RankCircuits.Cash.Proof.normAtom ℝ q8 q6) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q257 rfl) q267 q269
     have q271 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q133 rfl
     have q272 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q262) (@Eq.refl Bool true)
     have q273 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q268
     have q274 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q268 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q268 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q268) q271 q272 q273
     have q276 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q180) rfl
     have q277 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q5 q24 q180 _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q93 q24 _ q24 500 (@RankCircuits.Cash.Proof.epsR ℝ q8 q24))) rfl
     let q278 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q180
     let q279 := RankCircuits.Cash.Proof.pre q93 500 q24
     let q280 := RankCircuits.Cash.Proof.pre q5 1 q279
     let q281 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q280
     have q282 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q276 q277 (@RankCircuits.Cash.Proof.ajs ℝ q8 q278 q281)
     have q284 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ q194 _ q200 _ q17 (@RankCircuits.Cash.Proof.normNeg ℝ _ q194 q201 q200
       (@RankCircuits.Cash.Proof.normAtom ℝ q8 q194) q197) (@RankCircuits.Cash.Proof.aj ℝ _ _ q200)) (@RankCircuits.Cash.Proof.both ℝ _ _ q200 q20 q201 _ _ _ q19 q199 q34))
       (@RankCircuits.Cash.Proof.both ℝ _ q20 q201 _ q200 _ _ _ q35 q197 q34)
     let q285 := Db.rkey p (Catalog.Fork.i f) - q194
     let q286 := |q285|
     let q287 := RankCircuits.Cash.Proof.pre q286 1 RankCircuits.Cash.Proof.eps
     let q288 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q287
     let q289 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q18
     have q290 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q289 q288) q200
     have q291 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q8 q288 q289) q290
     have q292 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q286) q284 q291
     let q293 := |q285|
     let q294 := -q285
     have q295 := @And.right (0 ≤ q293) (q285 ≤ q293 ∧ q294 ≤ q293 ∧ (q293 = q285 ∨ q293 = q294)) (@RankCircuits.Cash.Rules.abs_rule ℝ q8 q285)
     have q296 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q292 (And.left (And.right q295))
     have q297 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q13) (@Eq.refl Bool true)
     have q298 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q18) rfl
     have q299 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q11) rfl
     have q300 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q298 q299 (@RankCircuits.Cash.Proof.aj ℝ _ q289 _)
     let q301 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q11
     let q302 := RankCircuits.Cash.Proof.node q289 q301
     let q303 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q13
     have q304 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q300 q297 (@RankCircuits.Cash.Proof.aj ℝ q8 q302 q303)
     have q305 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q24) rfl
     let q306 := RankCircuits.Cash.Proof.node q302 q303
     have q307 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q304 q305 (@RankCircuits.Cash.Proof.aj ℝ q8 q306 q253)
     have q308 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q18) rfl
     have q309 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q11) rfl
     have q310 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q308 q309 (@RankCircuits.Cash.Proof.aj ℝ q8 q20 q15)
     have q311 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q13) rfl
     have q312 := @RankCircuits.Cash.Proof.mulL ℝ _ q302 q303 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q21 q14 q27 q310 q311 (@RankCircuits.Cash.Proof.aj ℝ q8 q21 q14)
     have q313 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q24) rfl
     have q314 := @RankCircuits.Cash.Proof.mulL ℝ _ q306 q253 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q27 q28 q44 q312 q313 (@RankCircuits.Cash.Proof.aj ℝ q8 q27 q28)
     have q316 := @RankCircuits.Cash.Proof.right0 ℝ _ q20 q15 q289 RankCircuits.Cash.Proof.z q15 q19 (@RankCircuits.Cash.Proof.azl ℝ q8 q15)
     let q317 := RankCircuits.Cash.Proof.node q288 q14
     have q318 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q316 (@RankCircuits.Cash.Proof.aj ℝ q8 q288 q14) (@RankCircuits.Cash.Proof.aj ℝ q8 q15 q317)
     have q319 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q15 q317) (RankCircuits.Cash.Proof.node q28 q200)
     have q320 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q318 (@RankCircuits.Cash.Proof.ajs ℝ q8 q200 q28) q319
     have q322 := @RankCircuits.Cash.Proof.preR ℝ _ q93 q287 RankCircuits.Cash.Proof.eps q287 500 (@RankCircuits.Cash.Proof.epsR ℝ q8 q287)
     have q323 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q322 (@Eq.refl Bool true)
     have q324 := RankCircuits.Cash.Proof.preR q93 _ _ _ 500 (@RankCircuits.Cash.Proof.epsR ℝ q8 q13)
     have q325 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q324 rfl
     let q326 := RankCircuits.Cash.Proof.pre q93 500 q287
     let q327 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q326
     let q328 := RankCircuits.Cash.Proof.pre q93 500 q13
     let q329 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q328
     have q330 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q323 q325 (@RankCircuits.Cash.Proof.ajs ℝ q8 q327 q329)
     have q331 := RankCircuits.Cash.Proof.preR q93 _ _ _ 500 (@RankCircuits.Cash.Proof.epsR ℝ q8 q11)
     have q332 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q331 rfl
     let q333 := RankCircuits.Cash.Proof.pre q93 500 q11
     let q334 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q333
     let q335 := RankCircuits.Cash.Proof.node q329 q327
     have q336 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q332 q330 (@RankCircuits.Cash.Proof.aj ℝ q8 q334 q335)
     have q337 := RankCircuits.Cash.Proof.preR q93 _ _ _ 500 (@RankCircuits.Cash.Proof.epsR ℝ q8 q24)
     have q338 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q337 rfl
     have q339 := RankCircuits.Cash.Proof.preR q93 _ _ _ 500 (@RankCircuits.Cash.Proof.epsR ℝ q8 q196)
     have q340 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q339 rfl
     let q341 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q279
     let q342 := RankCircuits.Cash.Proof.pre q93 500 q196
     let q343 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q342
     have q344 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q338 q340 (@RankCircuits.Cash.Proof.aj ℝ q8 q341 q343)
     let q345 := RankCircuits.Cash.Proof.node q341 q343
     have q346 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q334 q335) q345
     have q347 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q336 q344 q346
     let q349 := q93 ^ 500
     let q350 := RankCircuits.Cash.Proof.pre q349⁻¹ 1 RankCircuits.Cash.Proof.eps
     have q351 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q350) (@Eq.refl Bool true)
     have q352 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q8) (@RankCircuits.Cash.Proof.normAtom ℝ q8 (q349⁻¹)) q351
     have q353 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q8 1 q349) q352
     have q354 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q287 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q355 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q287
     have q356 := @RankCircuits.Cash.Proof.normNeg ℝ _ q286 q288 q355 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q286) q354
     let q357 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q350
     have q358 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q353 q356 (@RankCircuits.Cash.Proof.aj ℝ q8 q357 q355)
     have q359 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q358 ei
     have q360 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q322 rfl
     have q361 := @RankCircuits.Cash.Proof.preR ℝ _ q93 q350 RankCircuits.Cash.Proof.eps q350 500 (@RankCircuits.Cash.Proof.epsR ℝ q8 q350)
     have q362 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q361 (@Eq.refl Bool true)
     let q363 := RankCircuits.Cash.Proof.pre q93 500 q350
     let q364 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q363
     let q365 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q326
     have q366 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q362 q360 (@RankCircuits.Cash.Proof.aj ℝ q8 q364 q365)
     have q367 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q359 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q53 rfl) q366
     have q368 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q93 _ _ _ 7 7 q133) rfl
     have q369 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q93 _ _ _ 6 1 q133) rfl
     have q370 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q139 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q93) q369
     have q371 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q370 q368
     have q372 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q93 _ _ _ 14 1 q133) rfl
     have q373 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q371 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q93) q372
     have q374 := RankCircuits.Cash.Proof.preB q93 _ _ _ 15 15 q133
     have q375 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q374 rfl
     have q376 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q373 q375
     have q377 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q93 _ _ _ 30 1 q133) rfl
     have q378 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q376 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q93) q377
     have q379 := RankCircuits.Cash.Proof.preB q93 _ _ _ 31 31 q133
     have q380 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q379 rfl
     have q381 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q378 q380
     have q382 := RankCircuits.Cash.Proof.preB q93 _ _ _ 62 62 q133
     have q383 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q382 rfl
     have q384 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q381 q383
     have q385 := RankCircuits.Cash.Proof.preB q93 _ _ _ 124 1 q133
     have q386 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q385 rfl
     have q387 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q384 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q93) q386
     have q388 := RankCircuits.Cash.Proof.preB q93 _ _ _ 125 125 q133
     have q389 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q388 rfl
     have q390 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q387 q389
     have q391 := RankCircuits.Cash.Proof.preB q93 _ _ _ 250 250 q133
     have q392 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q391 rfl
     have q393 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q390 q392
     have q394 := RankCircuits.Cash.Proof.preL q93 _ _ _ 500 (@RankCircuits.Cash.Proof.epsL ℝ q8 q350)
     have q395 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q394 rfl
     have q396 := @RankCircuits.Cash.Proof.ajs ℝ q8 q364 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     let q397 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q180
     have q398 := Grains.Proof.invert q349 q397 q357 q364 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q364) q393 (@RankCircuits.Cash.Proof.normAtom ℝ q8 (q349⁻¹)) (Grains.Proof.pos
       (⟨1, 0, 0⟩) _ q53 rfl) q395 q396
     have q399 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q363) (@Eq.refl Bool true)
     have q400 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q363)
     have q401 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q165 q399 q400
     have q402 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q367 (RankCircuits.Cash.Proof.heqMul _ _ _ q398 q401) (@RankCircuits.Cash.Proof.left0 ℝ _ q364 q365 _ _ _
       (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q364 _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q363 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q365))
     have q403 := @RankCircuits.Cash.Proof.ajs ℝ q8 q334 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have q404 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q326 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q405 := @RankCircuits.Cash.Proof.left1 ℝ _ q329 q327 q365 RankCircuits.Cash.Proof.z q329 q404 (@RankCircuits.Cash.Proof.azr ℝ q8 q329)
     let q406 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q334
     have q407 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q403 q405 (@RankCircuits.Cash.Proof.aj ℝ q8 q406 q329)
     have q408 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q406 q329) q345
     have q409 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q407 q408
     let q411 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
     have q412 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q411) rfl
     have q413 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q333 RankCircuits.Cash.Proof.eps q333 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q333)
     have q414 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q413 (@Eq.refl Bool true)
     let q415 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q411
     let q416 := RankCircuits.Cash.Proof.pre q5 1 q333
     let q417 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q416
     have q418 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q412 q414 (@RankCircuits.Cash.Proof.ajs ℝ q8 q415 q417)
     have q419 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q328 RankCircuits.Cash.Proof.eps q328 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q328)
     have q420 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q419 (@Eq.refl Bool true)
     let q421 := RankCircuits.Cash.Proof.node q417 q415
     let q422 := RankCircuits.Cash.Proof.pre q5 1 q328
     let q423 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q422
     have q424 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q418 q420 (@RankCircuits.Cash.Proof.ajs ℝ q8 q421 q423)
     have q425 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q279 RankCircuits.Cash.Proof.eps q279 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q279)
     have q426 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q425 (@Eq.refl Bool true)
     have q427 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q342 RankCircuits.Cash.Proof.eps q342 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q342)
     have q428 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q427 (@Eq.refl Bool true)
     let q429 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q280
     let q430 := RankCircuits.Cash.Proof.pre q5 1 q342
     let q431 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q430
     have q432 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q426 q428 (@RankCircuits.Cash.Proof.aj ℝ q8 q429 q431)
     have q433 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q424 q432 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q435 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q280 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q436 := @RankCircuits.Cash.Proof.left0 ℝ _ q281 q278 q429 RankCircuits.Cash.Proof.z q278 q435 (@RankCircuits.Cash.Proof.azl ℝ q8 q278)
     let q437 := RankCircuits.Cash.Proof.node q278 q431
     have q438 := @RankCircuits.Cash.Proof.right0 ℝ _ q429 q431 (RankCircuits.Cash.Proof.node q281 q278) q278 q437 q436 (@RankCircuits.Cash.Proof.aj ℝ q8 q278 q431)
     have q439 := @RankCircuits.Cash.Proof.aj ℝ q8 q437 (RankCircuits.Cash.Proof.node q423 q421)
     have q440 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q438 q439
     have q442 := RankCircuits.Cash.Proof.preB q93 _ _ _ 500 400 q133
     have q443 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q442 rfl
     have q444 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q5 q342 q162 _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q93 q196 _ q196 500 400
       (@RankCircuits.Cash.Proof.epsR ℝ q8 q196))) rfl
     let q445 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q93 900 RankCircuits.Cash.Proof.eps)
     let q446 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q245
     have q447 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q443 q444 (@RankCircuits.Cash.Proof.aj ℝ q8 q445 q446)
     have q448 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q5 q333 q162 _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q93 q11 _ q11 500 400
       (@RankCircuits.Cash.Proof.epsR ℝ q8 q11))) rfl
     have q449 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q8 q162)
     have q450 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q449 rfl
     let q451 := RankCircuits.Cash.Proof.pre q5 1 (RankCircuits.Cash.Proof.pre q93 900 q11)
     let q452 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q451
     let q453 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 1 q162)
     have q454 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q448 q450 (@RankCircuits.Cash.Proof.aj ℝ q8 q452 q453)
     have q455 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q5 q328 q162 _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q93 q13 _ q13 500 400
       (@RankCircuits.Cash.Proof.epsR ℝ q8 q13))) rfl
     let q456 := RankCircuits.Cash.Proof.pre q93 900 q13
     let q457 := RankCircuits.Cash.Proof.pre q5 1 q456
     let q458 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q457
     have q459 := @RankCircuits.Cash.Proof.aj ℝ q8 q458 (RankCircuits.Cash.Proof.node q452 q453)
     have q460 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q455 q454 q459
     have q461 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q447 q460 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q463 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q245 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q464 := @RankCircuits.Cash.Proof.right1 ℝ _ q445 q446 q246 RankCircuits.Cash.Proof.z q445 q463 (@RankCircuits.Cash.Proof.azr ℝ q8 q445)
     let q465 := RankCircuits.Cash.Proof.node q453 q183
     have q466 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q8 q183 q453) (@RankCircuits.Cash.Proof.aj ℝ q8 q452 q465)
     let q467 := RankCircuits.Cash.Proof.node q242 q458
     let q468 := RankCircuits.Cash.Proof.node q452 q465
     have q469 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q8 q242 q458) q466 (@RankCircuits.Cash.Proof.aj ℝ q8 q467 q468)
     have q470 := @RankCircuits.Cash.Proof.aj ℝ q8 q445 (RankCircuits.Cash.Proof.node q467 q468)
     have q471 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q464 q469 q470
     have q473 := RankCircuits.Cash.Proof.preB q93 _ _ _ 400 500 q133
     have q474 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q473 rfl
     have q475 := @RankCircuits.Cash.Proof.preB ℝ _ q93 RankCircuits.Cash.Proof.eps q58 q58 400 500 (@RankCircuits.Cash.Proof.epsL ℝ q8 q58)
     have q476 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q162 (RankCircuits.Cash.Proof.pre q93 500 q58) q176 1 q475
     have q477 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q476 (@Eq.refl Bool true)
     have q478 := @RankCircuits.Cash.Proof.preB ℝ _ q93 RankCircuits.Cash.Proof.eps q13 q13 400 500 (@RankCircuits.Cash.Proof.epsL ℝ q8 q13)
     have q479 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q162 q328 q456 1 q478
     have q480 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q479 (@Eq.refl Bool true)
     have q481 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q477 q480 (@RankCircuits.Cash.Proof.aj ℝ q8 q242 q458)
     have q482 := RankCircuits.Cash.Proof.preB q93 _ _ _ 400 500 (@RankCircuits.Cash.Proof.epsL ℝ q8 q11)
     have q483 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q5 _ _ _ 1 q482) (@Eq.refl Bool true)
     have q484 := RankCircuits.Cash.Proof.preR q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q162)
     have q485 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q484 rfl
     have q486 := RankCircuits.Cash.Proof.preB q93 _ _ _ 400 100 q133
     have q487 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q5 _ _ _ 1 q486) rfl
     have q488 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q485 q487 (@RankCircuits.Cash.Proof.aj ℝ q8 q453 q183)
     have q489 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q483 q488 (@RankCircuits.Cash.Proof.aj ℝ q8 q452 q465)
     have q490 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q481 q489 (@RankCircuits.Cash.Proof.aj ℝ q8 q467 q468)
     have q491 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q474 q490 q470
     have q493 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q5 _ q162 q176 1 (@RankCircuits.Cash.Proof.preB ℝ _ q93 q58 _ q58 500 400
       (@RankCircuits.Cash.Proof.epsR ℝ q8 q58))) rfl
     have q494 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q493 q455 (@RankCircuits.Cash.Proof.aj ℝ q8 q242 q458)
     have q495 := RankCircuits.Cash.Proof.preB q93 _ _ _ 100 400 q133
     have q496 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q5 _ _ _ 1 q495) rfl
     have q497 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q450 q496 (@RankCircuits.Cash.Proof.aj ℝ q8 q453 q183)
     have q498 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q448 q497 (@RankCircuits.Cash.Proof.aj ℝ q8 q452 q465)
     have q499 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q494 q498 (@RankCircuits.Cash.Proof.aj ℝ q8 q467 q468)
     have q500 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q443 q499 q470
     have q502 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q177 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q503 := @RankCircuits.Cash.Proof.left0 ℝ _ q178 q175 q242 RankCircuits.Cash.Proof.z q175 q502 (@RankCircuits.Cash.Proof.azl ℝ q8 q175)
     let q504 := RankCircuits.Cash.Proof.node q175 q458
     have q505 := @RankCircuits.Cash.Proof.right0 ℝ _ q242 q458 q184 q175 q504 q503 (@RankCircuits.Cash.Proof.aj ℝ q8 q175 q458)
     have q506 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q181 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     let q507 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q181
     have q508 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q506 (@RankCircuits.Cash.Proof.aj ℝ q8 q453 q507)
     let q509 := RankCircuits.Cash.Proof.node q453 q507
     have q510 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q508 (@RankCircuits.Cash.Proof.aj ℝ q8 q452 q509)
     let q511 := RankCircuits.Cash.Proof.node q452 q509
     have q512 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q505 q510 (@RankCircuits.Cash.Proof.aj ℝ q8 q504 q511)
     let q513 := RankCircuits.Cash.Proof.node q189 q445
     let q514 := RankCircuits.Cash.Proof.node q504 q511
     have q515 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q8 q189 q445) q512 (@RankCircuits.Cash.Proof.aj ℝ q8 q513 q514)
     have q517 := @RankCircuits.Cash.Proof.preB ℝ _ q93 RankCircuits.Cash.Proof.eps q73 q73 400 500 (@RankCircuits.Cash.Proof.epsL ℝ q8 q73)
     let q518 := RankCircuits.Cash.Proof.pre q93 500 q73
     have q519 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q162 q518 q187 1 q517
     have q520 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q519 (@Eq.refl Bool true)
     have q521 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q520 q474 (@RankCircuits.Cash.Proof.aj ℝ q8 q189 q445)
     have q522 := @RankCircuits.Cash.Proof.preB ℝ _ q93 RankCircuits.Cash.Proof.eps q61 q61 400 500 (@RankCircuits.Cash.Proof.epsL ℝ q8 q61)
     have q523 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q162 (RankCircuits.Cash.Proof.pre q93 500 q61) q173 1 q522
     have q524 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q523 (@Eq.refl Bool true)
     have q525 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q524 q480 (@RankCircuits.Cash.Proof.aj ℝ q8 q175 q458)
     have q526 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preR q5 _ _ _ 1 q486) rfl
     have q527 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q485 q526 (@RankCircuits.Cash.Proof.aj ℝ q8 q453 q507)
     have q528 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q483 q527 (@RankCircuits.Cash.Proof.aj ℝ q8 q452 q509)
     have q529 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q525 q528 (@RankCircuits.Cash.Proof.aj ℝ q8 q504 q511)
     have q530 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q521 q529 (@RankCircuits.Cash.Proof.aj ℝ q8 q513 q514)
     have q532 := RankCircuits.Cash.Proof.preB q93 _ _ _ 500 400 (@RankCircuits.Cash.Proof.epsR ℝ q8 q73)
     have q533 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q5 _ _ _ 1 q532) rfl
     have q534 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q533 q443 (@RankCircuits.Cash.Proof.aj ℝ q8 q189 q445)
     have q535 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q5 _ q162 q173 1 (@RankCircuits.Cash.Proof.preB ℝ _ q93 q61 _ q61 500 400
       (@RankCircuits.Cash.Proof.epsR ℝ q8 q61))) rfl
     have q536 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q535 q455 (@RankCircuits.Cash.Proof.aj ℝ q8 q175 q458)
     have q537 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preL q5 _ _ _ 1 q495) rfl
     have q538 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q450 q537 (@RankCircuits.Cash.Proof.aj ℝ q8 q453 q507)
     have q539 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q448 q538 (@RankCircuits.Cash.Proof.aj ℝ q8 q452 q509)
     have q540 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q536 q539 (@RankCircuits.Cash.Proof.aj ℝ q8 q504 q511)
     have q541 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q534 q540 (@RankCircuits.Cash.Proof.aj ℝ q8 q513 q514)
     let q543 := q2 - q56
     let q544 := |q543|
     have q545 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q71 q33 q34
     have q546 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q2 q56 q14 q68 _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q2) (@RankCircuits.Cash.Proof.normNeg ℝ _ q56 q62 q68
       (@RankCircuits.Cash.Proof.normAtom ℝ q8 q56) q66) (@RankCircuits.Cash.Proof.ajs ℝ _ q14 q68)) q545
     let q547 := RankCircuits.Cash.Proof.pre q544 1 RankCircuits.Cash.Proof.eps
     let q548 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q547
     have q549 := @RankCircuits.Cash.Proof.aj ℝ q8 q62 (RankCircuits.Cash.Proof.node q303 q548)
     have q550 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q8 q548 q303) q549
     have q551 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q544) q546 q550
     let q552 := |q543|
     let q553 := -q543
     have q554 := @And.right (0 ≤ q552) (q543 ≤ q552 ∧ q553 ≤ q552 ∧ (q552 = q543 ∨ q552 = q553)) (@RankCircuits.Cash.Rules.abs_rule ℝ q8 q543)
     have q555 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q551 (And.left q554)
     have q556 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q96 rfl
     have q557 := RankCircuits.Cash.Proof.preR q93 _ _ _ 400 (@RankCircuits.Cash.Proof.epsR ℝ q8 q13)
     have q558 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q557 rfl
     have q559 := @RankCircuits.Cash.Proof.preR ℝ _ q93 q547 RankCircuits.Cash.Proof.eps q547 400 (@RankCircuits.Cash.Proof.epsR ℝ q8 q547)
     have q560 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q559 (@Eq.refl Bool true)
     let q561 := RankCircuits.Cash.Proof.pre q93 400 q13
     let q562 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q561
     let q563 := RankCircuits.Cash.Proof.pre q93 400 q547
     let q564 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q563
     have q565 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q558 q560 (@RankCircuits.Cash.Proof.aj ℝ q8 q562 q564)
     let q566 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q100
     let q567 := RankCircuits.Cash.Proof.node q562 q564
     have q568 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q556 q565 (@RankCircuits.Cash.Proof.aj ℝ q8 q566 q567)
     have q569 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q555 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q54 rfl) q568
     have q570 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q547 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q571 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q547
     have q572 := @RankCircuits.Cash.Proof.normNeg ℝ _ q544 q548 q571 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q544) q570
     have q573 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q118 q572 (@RankCircuits.Cash.Proof.ajs ℝ q8 q122 q571)
     have q574 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q573 en
     have q575 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q559 rfl
     let q576 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q563
     have q577 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q575 q127 (@RankCircuits.Cash.Proof.aj ℝ q8 q576 q129)
     have q578 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q574 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q54 rfl) q577
     have q579 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q578 (RankCircuits.Cash.Proof.heqMul _ _ _ q164 q168) (@RankCircuits.Cash.Proof.both ℝ _ q576 q129 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q576 _)
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q128 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
     have q580 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q563 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q581 := @RankCircuits.Cash.Proof.left1 ℝ _ q562 q564 q576 RankCircuits.Cash.Proof.z q562 q580 (@RankCircuits.Cash.Proof.azr ℝ q8 q562)
     let q582 := RankCircuits.Cash.Proof.node q566 q562
     have q583 := @RankCircuits.Cash.Proof.left1 ℝ _ q566 q567 q576 q562 q582 q581 (@RankCircuits.Cash.Proof.aj ℝ q8 q566 q562)
     have q584 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q582
     have q585 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q583 q584
     have q586 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q569 q579 q585
     have q587 := RankCircuits.Cash.Proof.preB q93 _ _ _ 400 500 (@RankCircuits.Cash.Proof.epsR ℝ q8 q61)
     have q588 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q5 _ _ _ 1 q587) rfl
     have q589 := RankCircuits.Cash.Proof.preB q93 _ _ _ 400 500 (@RankCircuits.Cash.Proof.epsR ℝ q8 q13)
     have q590 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q5 _ _ _ 1 q589) rfl
     let q591 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q174
     let q592 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q457
     have q593 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q588 q590 (@RankCircuits.Cash.Proof.aj ℝ q8 q591 q592)
     have q594 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q182 q593 (@RankCircuits.Cash.Proof.ajs ℝ _ q183 _)
     have q595 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q586 q192 q594
     have q596 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q174 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q597 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q457 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q598 := @RankCircuits.Cash.Proof.both ℝ _ q175 q458 q591 q592 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q596 q597 q34
     have q599 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q181 (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
     let q600 := RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ q181
     have q601 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q599 (@RankCircuits.Cash.Proof.aj ℝ q8 q453 q600)
     let q602 := RankCircuits.Cash.Proof.node q453 q600
     have q603 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q601 (@RankCircuits.Cash.Proof.aj ℝ q8 q452 q602)
     let q604 := RankCircuits.Cash.Proof.node q452 q602
     have q605 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q598 q603 (@RankCircuits.Cash.Proof.azl ℝ q8 q604)
     let q606 := RankCircuits.Cash.Proof.node q591 q592
     have q607 := @RankCircuits.Cash.Proof.left1 ℝ _ q513 q514 (RankCircuits.Cash.Proof.node q606 q183) q604 (RankCircuits.Cash.Proof.node q513 q604) q605 (@RankCircuits.Cash.Proof.aj ℝ q8 q513 q604)
     have q609 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (RankCircuits.Cash.Proof.preR q5 _ _ _ 1 q486) rfl
     have q610 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q485 q609 (@RankCircuits.Cash.Proof.aj ℝ q8 q453 q600)
     have q611 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q483 q610 (@RankCircuits.Cash.Proof.aj ℝ q8 q452 q602)
     have q612 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q521 q611 (@RankCircuits.Cash.Proof.aj ℝ q8 q513 q604)
     have q614 := RankCircuits.Cash.Proof.preB q93 _ _ _ 500 500 q133
     have q615 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q614 rfl
     have q616 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q5 q518 q180 _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q93 q73 _ q73 500 500
       (@RankCircuits.Cash.Proof.epsR ℝ q8 q73))) rfl
     let q617 := RankCircuits.Cash.Proof.pre q5 1 (RankCircuits.Cash.Proof.pre q93 1000 q73)
     let q618 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q617
     let q619 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q93 1000 RankCircuits.Cash.Proof.eps)
     have q620 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q616 q615 (@RankCircuits.Cash.Proof.ajs ℝ q8 q618 q619)
     have q621 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q8 q180)
     have q622 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q621 rfl
     have q623 := RankCircuits.Cash.Proof.preB q93 _ _ _ 100 500 q133
     have q624 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (RankCircuits.Cash.Proof.preL q5 _ _ _ 1 q623) rfl
     let q625 := RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 1 (RankCircuits.Cash.Proof.pre q93 600 RankCircuits.Cash.Proof.eps))
     have q626 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q622 q624 (@RankCircuits.Cash.Proof.ajs ℝ q8 q183 q625)
     have q627 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q5 q333 q180 _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q93 q11 _ q11 500 500
       (@RankCircuits.Cash.Proof.epsR ℝ q8 q11))) rfl
     let q628 := RankCircuits.Cash.Proof.pre q5 1 (RankCircuits.Cash.Proof.pre q93 1000 q11)
     let q629 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q628
     let q630 := RankCircuits.Cash.Proof.node q625 q183
     have q631 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q627 q626 (@RankCircuits.Cash.Proof.aj ℝ q8 q629 q630)
     have q632 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q620 q631 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q634 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q36 q74 q34
     have q635 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ q55 q301 q77 _ q10 (@RankCircuits.Cash.Proof.normNeg ℝ _ q55 q79 q77
       (@RankCircuits.Cash.Proof.normAtom ℝ q8 q55) q74) (@RankCircuits.Cash.Proof.aj ℝ _ q301 q77)) (@RankCircuits.Cash.Proof.both ℝ _ q301 q77 q15 q79 _ _ _ q12 q76 q34)) q634
     let q636 := Db.rkey p (Catalog.Fork.k f) - q55
     let q637 := |q636|
     let q638 := RankCircuits.Cash.Proof.pre q637 1 RankCircuits.Cash.Proof.eps
     let q639 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q638
     have q640 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q301 q639) q77
     have q641 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q8 q639 q301) q640
     have q642 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q637) q635 q641
     let q643 := |q636|
     let q644 := -q636
     have q645 := @And.right (0 ≤ q643) (q636 ≤ q643 ∧ q644 ≤ q643 ∧ (q643 = q636 ∨ q643 = q644)) (@RankCircuits.Cash.Rules.abs_rule ℝ q8 q636)
     have q646 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q642 (And.left (And.right q645))
     have q647 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q331 rfl
     have q648 := @RankCircuits.Cash.Proof.preR ℝ _ q93 q638 RankCircuits.Cash.Proof.eps q638 500 (@RankCircuits.Cash.Proof.epsR ℝ q8 q638)
     have q649 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q648 (@Eq.refl Bool true)
     let q650 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q333
     let q651 := RankCircuits.Cash.Proof.pre q93 500 q638
     let q652 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q651
     have q653 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q647 q649 (@RankCircuits.Cash.Proof.aj ℝ q8 q650 q652)
     have q654 := RankCircuits.Cash.Proof.preR q93 _ _ _ 500 (@RankCircuits.Cash.Proof.epsR ℝ q8 q73)
     have q655 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q654 rfl
     have q656 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q650 q652) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q518)
     have q657 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q653 q655 q656
     have q658 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q646 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q53 rfl) q657
     have q659 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q638 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q660 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q638
     have q661 := @RankCircuits.Cash.Proof.normNeg ℝ _ q637 q639 q660 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q637) q659
     have q662 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q353 q661 (@RankCircuits.Cash.Proof.aj ℝ q8 q357 q660)
     have q663 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q662 ek
     have q664 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q648 rfl
     have q665 := @RankCircuits.Cash.Proof.aj ℝ q8 q364 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q651)
     have q666 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q362 q664 q665
     have q667 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q663 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q53 rfl) q666
     have q668 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q667 (RankCircuits.Cash.Proof.heqMul _ _ _ q398 q401) (@RankCircuits.Cash.Proof.left0 ℝ _ q364 _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q364 _ _
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q363 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q669 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q658 q668 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ q650 q652 _ _ _ _ _
       (@RankCircuits.Cash.Proof.ajs ℝ _ q650 _) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q651 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q670 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q5 q333 q180 _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q93 q11 _ q11 500 500
       (@RankCircuits.Cash.Proof.epsR ℝ q8 q11))) rfl
     let q671 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q628
     have q672 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q182 q670 (@RankCircuits.Cash.Proof.ajs ℝ q8 q183 q671)
     have q673 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q5 q518 q180 _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q93 q73 _ q73 500 500
       (@RankCircuits.Cash.Proof.epsR ℝ q8 q73))) rfl
     let q674 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q617
     have q675 := @RankCircuits.Cash.Proof.ajs ℝ q8 (RankCircuits.Cash.Proof.node q671 q183) q674
     have q676 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q672 q673 q675
     have q677 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q669 q192 q676
     have q678 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q617 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q679 := @RankCircuits.Cash.Proof.left1 ℝ _ q619 q618 q674 RankCircuits.Cash.Proof.z q619 q678 (@RankCircuits.Cash.Proof.azr ℝ q8 q619)
     have q680 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q628 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q681 := RankCircuits.Cash.Proof.node q625 q507
     have q682 := @RankCircuits.Cash.Proof.left1 ℝ _ q625 q183 q183 q507 q681 q506 (@RankCircuits.Cash.Proof.aj ℝ q8 q625 q507)
     have q683 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q680 q682 (@RankCircuits.Cash.Proof.azl ℝ q8 q681)
     have q684 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q679 q683 (@RankCircuits.Cash.Proof.aj ℝ q8 q619 q681)
     have q686 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q614 rfl
     have q687 := RankCircuits.Cash.Proof.preR q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q180)
     have q688 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q687 rfl
     have q689 := RankCircuits.Cash.Proof.preB q93 _ _ _ 500 100 q133
     have q690 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (RankCircuits.Cash.Proof.preR q5 _ _ _ 1 q689) rfl
     have q691 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q688 q690 (@RankCircuits.Cash.Proof.ajs ℝ q8 q507 q625)
     have q692 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q686 q691 (@RankCircuits.Cash.Proof.aj ℝ q8 q619 q681)
     have q694 := Grains.Proof.step _ _ _ q51 (@Grains.Proof.head q5 q93 1000000 _ (@Grains.Proof.tail _ q5 64 _ q50)) 100 500 _ 400 _ _ (Grains.Proof.nil q93) rfl
     have q695 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q48 q49) (Grains.Proof.head _ _ _ _ q50) 1 0 _ 399999999 (RankCircuits.Cash.Proof.pre q93 100 RankCircuits.Cash.Proof.eps) q180 q694 rfl
     let q696 := RankCircuits.Cash.Proof.pre q5 1 (RankCircuits.Cash.Proof.pre q93 100 RankCircuits.Cash.Proof.eps)
     have q697 := Grains.Proof.step _ _ _ q48 q49 0 0 _ 25599999936 q696 q180 q695 rfl
     have q698 := Grains.Proof.step _ _ _ q47 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 819199997952 q696 q180 q697 rfl
     have q699 := Grains.Proof.step _ _ _ q46 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 26214399934464 q696 q180 q698 rfl
     have q700 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q45 0 0 _ 26214399934464 q696 q180 q699 rfl
     have q701 := Grains.Proof.repay 1000000 26214399934464 13 q696 q180 (RankCircuits.Cash.Proof.node q397 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q696))
       (Grains.Proof.b_one 1000000 rfl) q700 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ q397)
     have q702 := @RankCircuits.Cash.Proof.hpos ℝ q8 (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
     have q703 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q180) rfl
     have q704 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨0, 3, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q696) rfl
     let q705 := RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ q696
     have q706 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q180) q705
     have q707 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q703 q704 q706
     have q708 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q701 q702 q707
     have q709 := Grains.Proof.step _ _ _ q51 (@Grains.Proof.head q5 q93 1000000 _ (@Grains.Proof.tail _ q5 64 _ q50)) 0 500 _ 500 _ _ (Grains.Proof.nil q93) rfl
     have q710 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q48 q49) (Grains.Proof.head _ _ _ _ q50) 1 0 _ 499999999 RankCircuits.Cash.Proof.eps q180 q709 rfl
     have q711 := Grains.Proof.step _ _ _ q48 q49 0 0 _ 31999999936 q411 q180 q710 rfl
     have q712 := Grains.Proof.step _ _ _ q47 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 1023999997952 q411 q180 q711 rfl
     have q713 := Grains.Proof.step _ _ _ q46 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 32767999934464 q411 q180 q712 rfl
     have q714 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q45 0 0 _ 32767999934464 q411 q180 q713 rfl
     have q715 := Grains.Proof.repay 1000000 32767999934464 13 q411 q180 (RankCircuits.Cash.Proof.node q397 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q411))
       (Grains.Proof.b_one 1000000 rfl) q714 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ q397)
     have q716 := @RankCircuits.Cash.Proof.hpos ℝ q8 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
     have q717 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q180) rfl
     have q718 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q411) rfl
     let q719 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q411
     have q720 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q180) q719
     have q721 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q717 q718 q720
     have q722 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q715 q716 q721
     have q723 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q180 (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨1, 0, 199999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
     let q724 := RankCircuits.Cash.Proof.node q719 q705
     have q725 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 199999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q180) q724
     have q726 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q723 (@RankCircuits.Cash.Proof.ajs ℝ q8 q705 q719) q725
     have q727 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q708 q722 q726
     have q728 := Grains.Proof.pos (⟨199999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 199999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q53 rfl
     have q729 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q180 (⟨1, 0, 199999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨199999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 199999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
     have q730 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q729 (@RankCircuits.Cash.Proof.aj ℝ q8 q397 q724)
     have q731 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q727 q728 q730
     have q735 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q637) (@RankCircuits.Cash.Proof.normNeg ℝ _ q636 _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ q55 q301 q77 _ q10
       (@RankCircuits.Cash.Proof.normNeg ℝ _ q55 q79 q77 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q55) q74) (@RankCircuits.Cash.Proof.aj ℝ _ q301 q77)) (@RankCircuits.Cash.Proof.both ℝ _ q301 q77 q15 q79 _ _ _ q12 q76 q34))
       (@RankCircuits.Cash.Proof.right0 ℝ _ q15 q79 q639 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q639 q15) (@RankCircuits.Cash.Proof.aj ℝ _ _ q79))
     have q736 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q735 (And.left q645)
     have q737 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q654 rfl
     have q738 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q332 q649 (@RankCircuits.Cash.Proof.aj ℝ q8 q334 q652)
     let q739 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q518
     have q740 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q334 q652) q739
     have q741 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q738 q737 q740
     have q742 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q736 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q53 rfl) q741
     have q743 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q742 q668 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q739 _ q406 _
       (@RankCircuits.Cash.Proof.both ℝ _ q334 q652 _ _ q406 _ q406 q403 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q651 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q406)) (@RankCircuits.Cash.Proof.aj ℝ _ q406 q739))
     have q744 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q5 q333 q180 _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q93 q11 _ q11 500 500
       (@RankCircuits.Cash.Proof.epsR ℝ q8 q11))) rfl
     let q745 := RankCircuits.Cash.Proof.node q629 q183
     have q746 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q334 q183 q183 q629 q745 q182 q744 (@RankCircuits.Cash.Proof.ajs ℝ q8 q183 q629)
     have q747 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q5 q518 q180 _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q93 q73 _ q73 500 500
       (@RankCircuits.Cash.Proof.epsR ℝ q8 q73))) rfl
     have q748 := @RankCircuits.Cash.Proof.mulL ℝ _ q406 q739 q183 q745 q618 (RankCircuits.Cash.Proof.node q618 q745) q746 q747 (@RankCircuits.Cash.Proof.ajs ℝ q8 q745 q618)
     have q749 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q743 q192 q748
     have q750 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q751 := @RankCircuits.Cash.Proof.both ℝ _ q62 q303 q68 q14 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q66 q750 q34
     have q752 := @RankCircuits.Cash.Proof.normNeg ℝ _ q553 (RankCircuits.Cash.Proof.node q62 q303) (RankCircuits.Cash.Proof.node q68 q14) q546 q751
     have q753 := @RankCircuits.Cash.Proof.aj ℝ q8 q68 (RankCircuits.Cash.Proof.node q14 q548)
     have q754 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q8 q548 q14) q753
     have q755 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q544) q752 q754
     have q756 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q755 (And.left (And.right q554))
     have q757 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q557 rfl
     let q758 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q561
     have q759 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q757 q560 (@RankCircuits.Cash.Proof.aj ℝ q8 q758 q564)
     let q760 := RankCircuits.Cash.Proof.node q758 q564
     have q761 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q97 q759 (@RankCircuits.Cash.Proof.aj ℝ q8 q101 q760)
     have q762 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q756 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q54 rfl) q761
     have q763 := @RankCircuits.Cash.Proof.left1 ℝ _ q758 q564 q576 RankCircuits.Cash.Proof.z q758 q580 (@RankCircuits.Cash.Proof.azr ℝ q8 q758)
     let q764 := RankCircuits.Cash.Proof.node q101 q758
     have q765 := @RankCircuits.Cash.Proof.left1 ℝ _ q101 q760 q576 q758 q764 q763 (@RankCircuits.Cash.Proof.aj ℝ q8 q101 q758)
     have q766 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q764
     have q767 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q765 q766
     have q768 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q762 q579 q767
     have q769 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q768 q192 (@RankCircuits.Cash.Proof.mulL ℝ _ _ q764 q183 q183 q504 _ q182 (@RankCircuits.Cash.Proof.mulL ℝ _ q101 q758 q183 q175 q458 q504 q171
       (@RankCircuits.Cash.Proof.mLeaf ℝ _ q561 q181 q457 _ _ _ (RankCircuits.Cash.Proof.preR q5 _ _ _ 1 q589) (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.aj ℝ q8 q175 q458)) (@RankCircuits.Cash.Proof.ajs ℝ _ q183 q504))
     have q770 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q286) (@RankCircuits.Cash.Proof.normNeg ℝ _ q285 _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ q194 q289 q200 _ q17
       (@RankCircuits.Cash.Proof.normNeg ℝ _ q194 q201 q200 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q194) q197) (@RankCircuits.Cash.Proof.aj ℝ _ q289 q200)) (@RankCircuits.Cash.Proof.both ℝ _ q289 q200 q20 q201 _ _ _ q19 q199 q34))
       (@RankCircuits.Cash.Proof.right0 ℝ _ q20 q201 q288 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q288 q20) (@RankCircuits.Cash.Proof.aj ℝ _ _ q201))
     have q771 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q770 (And.left q295)
     have q772 := @RankCircuits.Cash.Proof.right0 ℝ _ q289 q301 q20 RankCircuits.Cash.Proof.z q301 q35 (@RankCircuits.Cash.Proof.azl ℝ q8 q301)
     let q773 := RankCircuits.Cash.Proof.node q288 q303
     have q774 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q772 (@RankCircuits.Cash.Proof.aj ℝ q8 q288 q303) (@RankCircuits.Cash.Proof.aj ℝ q8 q301 q773)
     have q775 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q301 q773) (RankCircuits.Cash.Proof.node q28 q201)
     have q776 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q774 (@RankCircuits.Cash.Proof.ajs ℝ q8 q201 q28) q775
     have q778 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q324 rfl
     let q779 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q328
     have q780 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q323 q778 (@RankCircuits.Cash.Proof.ajs ℝ q8 q327 q779)
     let q781 := RankCircuits.Cash.Proof.node q779 q327
     have q782 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q647 q780 (@RankCircuits.Cash.Proof.aj ℝ q8 q650 q781)
     have q783 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q339 rfl
     let q784 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q342
     have q785 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q338 q783 (@RankCircuits.Cash.Proof.aj ℝ q8 q341 q784)
     let q786 := RankCircuits.Cash.Proof.node q341 q784
     have q787 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q650 q781) q786
     have q788 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q782 q785 q787
     have q790 := @RankCircuits.Cash.Proof.ajs ℝ q8 q650 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have q791 := @RankCircuits.Cash.Proof.left1 ℝ _ q779 q327 q365 RankCircuits.Cash.Proof.z q779 q404 (@RankCircuits.Cash.Proof.azr ℝ q8 q779)
     let q792 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q650
     have q793 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q790 q791 (@RankCircuits.Cash.Proof.aj ℝ q8 q792 q779)
     have q794 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q792 q779) q786
     have q795 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q793 q794
     have q797 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q419 rfl
     have q798 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q413 rfl
     let q799 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q416
     have q800 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q412 q798 (@RankCircuits.Cash.Proof.ajs ℝ q8 q415 q799)
     let q801 := RankCircuits.Cash.Proof.node q799 q415
     let q802 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q422
     have q803 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q800 q797 (@RankCircuits.Cash.Proof.ajs ℝ q8 q801 q802)
     have q804 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q427 rfl
     let q805 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q430
     have q806 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q426 q804 (@RankCircuits.Cash.Proof.aj ℝ q8 q429 q805)
     have q807 := @RankCircuits.Cash.Proof.ajs ℝ q8 (RankCircuits.Cash.Proof.node q802 q801) (RankCircuits.Cash.Proof.node q429 q805)
     have q808 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q803 q806 q807
     have q811 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q5 q342 q162 _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q93 q196 _ q196 500 400
       (@RankCircuits.Cash.Proof.epsR ℝ q8 q196))) rfl
     have q812 := @RankCircuits.Cash.Proof.mulL ℝ _ q278 q805 q163 q445 q246 (RankCircuits.Cash.Proof.node q445 q246) q443 q811 (@RankCircuits.Cash.Proof.aj ℝ q8 q445 q246)
     have q813 := RankCircuits.Cash.Proof.preB q93 _ _ _ 500 400 (@RankCircuits.Cash.Proof.epsR ℝ q8 q13)
     have q814 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q5 _ _ _ 1 q813) rfl
     have q815 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q5 q333 q162 _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q93 q11 _ q11 500 400
       (@RankCircuits.Cash.Proof.epsR ℝ q8 q11))) rfl
     let q816 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q451
     have q817 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q815 q450 (@RankCircuits.Cash.Proof.aj ℝ q8 q816 q453)
     have q818 := @RankCircuits.Cash.Proof.aj ℝ q8 q592 (RankCircuits.Cash.Proof.node q816 q453)
     have q819 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q814 q817 q818
     have q820 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q812 q819 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q822 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q205 q204 q207 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q205) (RankCircuits.Cash.Proof.normNeg _ _ _ q195 q198)
       (@RankCircuits.Cash.Proof.right1 ℝ _ q67 q200 q207 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q207 q200) (@RankCircuits.Cash.Proof.aj ℝ _ q67 _))) (And.left q213)
     have q823 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q216 rfl
     let q824 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q220
     have q825 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q823 q219 (@RankCircuits.Cash.Proof.aj ℝ q8 q824 q223)
     have q826 := @RankCircuits.Cash.Proof.aj ℝ q8 q99 (RankCircuits.Cash.Proof.node q824 q223)
     have q827 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q95 q825 q826
     have q828 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q822 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q54 rfl) q827
     have q829 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q828 q238 (@RankCircuits.Cash.Proof.both ℝ _ q99 _ _ _ _ q824 _ (@RankCircuits.Cash.Proof.ajs ℝ _ q99 _)
       (@RankCircuits.Cash.Proof.left1 ℝ _ q824 q223 _ _ q824 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q222 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q824)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q824))
     have q830 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q5 q220 q180 _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q93 q196 _ q196 400 500
       (@RankCircuits.Cash.Proof.epsR ℝ q8 q196))) rfl
     have q831 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q182 q172 (@RankCircuits.Cash.Proof.ajs ℝ q8 q183 q178)
     have q832 := @RankCircuits.Cash.Proof.ajs ℝ q8 (RankCircuits.Cash.Proof.node q178 q183) q446
     have q833 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q831 q830 q832
     have q834 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q829 q192 q833
     have q835 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q463 (@RankCircuits.Cash.Proof.azr ℝ q8 q445)
     let q836 := RankCircuits.Cash.Proof.node q816 q465
     have q837 := @RankCircuits.Cash.Proof.left1 ℝ _ q816 q453 q183 q465 q836 (@RankCircuits.Cash.Proof.aj ℝ q8 q453 q183) (@RankCircuits.Cash.Proof.aj ℝ q8 q816 q465)
     let q838 := RankCircuits.Cash.Proof.node q178 q592
     have q839 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q8 q592 q178) q837 (@RankCircuits.Cash.Proof.aj ℝ q8 q838 q836)
     have q840 := @RankCircuits.Cash.Proof.aj ℝ q8 q445 (RankCircuits.Cash.Proof.node q838 q836)
     have q841 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q835 q839 q840
     have q843 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q479 rfl
     have q844 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q476 rfl
     have q845 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q844 q843 (@RankCircuits.Cash.Proof.aj ℝ q8 q178 q592)
     have q846 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q5 _ _ _ 1 q482) rfl
     have q847 := @RankCircuits.Cash.Proof.mulR ℝ _ q799 (RankCircuits.Cash.Proof.node q415 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q696)) q163 q816 q465 q836 q846 q488 (@RankCircuits.Cash.Proof.aj ℝ q8 q816 q465)
     have q848 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q845 q847 (@RankCircuits.Cash.Proof.aj ℝ q8 q838 q836)
     have q849 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q474 q848 q840
     have q851 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q5 _ q162 q176 1 (@RankCircuits.Cash.Proof.preB ℝ _ q93 q58 _ q58 500 400
       (@RankCircuits.Cash.Proof.epsR ℝ q8 q58))) rfl
     have q852 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q851 q814 (@RankCircuits.Cash.Proof.aj ℝ q8 q178 q592)
     have q853 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q852 (@RankCircuits.Cash.Proof.mulL ℝ _ q799 _ q163 q816 q465 q836 q815 q497 (@RankCircuits.Cash.Proof.aj ℝ q8 q816 q465)) (@RankCircuits.Cash.Proof.aj ℝ q8 q838 q836)
     have q854 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q443 q853 q840
     have q856 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q83 q82 q85 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q83) (RankCircuits.Cash.Proof.normNeg _ _ _ q70 q75)
       (@RankCircuits.Cash.Proof.right1 ℝ _ _ q77 q85 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q85 q77) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))) (And.left q91)
     have q857 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q215 q556 (@RankCircuits.Cash.Proof.ajs ℝ q8 q225 q566)
     have q858 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q103 rfl
     let q859 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q107
     have q860 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q858 q106 (@RankCircuits.Cash.Proof.aj ℝ q8 q859 q109)
     have q861 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q566 q225) (RankCircuits.Cash.Proof.node q859 q109)
     have q862 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q857 q860 q861
     have q863 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q856 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q54 rfl) q862
     have q864 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q863 q169 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ q859 _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       (@RankCircuits.Cash.Proof.left1 ℝ _ q859 q109 _ _ q859 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q108 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q859)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q859))
     have q865 := RankCircuits.Cash.Proof.preB q93 _ _ _ 400 500 (@RankCircuits.Cash.Proof.epsR ℝ q8 q73)
     have q866 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q5 _ _ _ 1 q865) rfl
     have q867 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q182 (@RankCircuits.Cash.Proof.mulL ℝ _ q566 q225 q183 q591 q242 _ q588 q241 (@RankCircuits.Cash.Proof.ajs ℝ _ q591 q242)) (@RankCircuits.Cash.Proof.ajs ℝ _ q183 _)
     let q868 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q188
     have q869 := @RankCircuits.Cash.Proof.ajs ℝ q8 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q242 q591) q183) q868
     have q870 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q867 q866 q869
     have q871 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q864 q192 q870
     have q872 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q502 (@RankCircuits.Cash.Proof.azl ℝ q8 q591)
     have q873 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q872 (@RankCircuits.Cash.Proof.aj ℝ q8 q591 q592)
     have q874 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q506 (@RankCircuits.Cash.Proof.aj ℝ q8 q453 q507)
     let q875 := RankCircuits.Cash.Proof.node q816 q509
     have q876 := @RankCircuits.Cash.Proof.left1 ℝ _ q816 q465 q183 q509 q875 q874 (@RankCircuits.Cash.Proof.aj ℝ q8 q816 q509)
     have q877 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q873 q876 (@RankCircuits.Cash.Proof.aj ℝ q8 q606 q875)
     let q878 := RankCircuits.Cash.Proof.node q868 q445
     let q879 := RankCircuits.Cash.Proof.node q606 q875
     have q880 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q8 q445 q868) q877 (@RankCircuits.Cash.Proof.aj ℝ q8 q878 q879)
     have q882 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q519 rfl
     have q883 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q882 q474 (@RankCircuits.Cash.Proof.aj ℝ q8 q868 q445)
     have q884 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q523 rfl
     have q885 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q884 q843 (@RankCircuits.Cash.Proof.aj ℝ q8 q591 q592)
     have q886 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q846 q527 (@RankCircuits.Cash.Proof.aj ℝ q8 q816 q509)
     have q887 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q885 q886 (@RankCircuits.Cash.Proof.aj ℝ q8 q606 q875)
     have q888 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q883 q887 (@RankCircuits.Cash.Proof.aj ℝ q8 q878 q879)
     have q890 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q5 _ q162 q173 1 (@RankCircuits.Cash.Proof.preB ℝ _ q93 q61 _ q61 500 400
       (@RankCircuits.Cash.Proof.epsR ℝ q8 q61))) rfl
     have q891 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q890 q814 (@RankCircuits.Cash.Proof.aj ℝ q8 q591 q592)
     have q892 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q891 (@RankCircuits.Cash.Proof.mulL ℝ _ q799 _ q163 q816 q509 q875 q815 q538 (@RankCircuits.Cash.Proof.aj ℝ q8 q816 q509)) (@RankCircuits.Cash.Proof.aj ℝ q8 q606 q875)
     have q893 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q5 _ _ _ 1 q532) rfl
     have q894 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q893 q443 (@RankCircuits.Cash.Proof.aj ℝ q8 q868 q445)
     have q895 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q894 q892 (@RankCircuits.Cash.Proof.aj ℝ q8 q878 q879)
     have q897 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q181 (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨3, 0, 0⟩) rfl
     have q898 := @RankCircuits.Cash.Proof.right1 ℝ _ q453 q507 q183 q600 q602 q897 (@RankCircuits.Cash.Proof.aj ℝ q8 q453 q600)
     let q899 := RankCircuits.Cash.Proof.node q816 q602
     have q900 := @RankCircuits.Cash.Proof.right1 ℝ _ q816 q509 q183 q602 q899 q898 (@RankCircuits.Cash.Proof.aj ℝ q8 q816 q602)
     have q901 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q598 q900 (@RankCircuits.Cash.Proof.azl ℝ q8 q899)
     have q902 := @RankCircuits.Cash.Proof.right1 ℝ _ q878 q879 (RankCircuits.Cash.Proof.node q504 q183) q899 (RankCircuits.Cash.Proof.node q878 q899) q901 (@RankCircuits.Cash.Proof.aj ℝ q8 q878 q899)
     have q905 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q5 q518 q180 _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q93 q73 _ q73 500 500
       (@RankCircuits.Cash.Proof.epsR ℝ q8 q73))) rfl
     have q906 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q905 q615 (@RankCircuits.Cash.Proof.ajs ℝ q8 q674 q619)
     have q907 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q5 q333 q180 _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q93 q11 _ q11 500 500
       (@RankCircuits.Cash.Proof.epsR ℝ q8 q11))) rfl
     have q908 := @RankCircuits.Cash.Proof.mulL ℝ _ q799 (RankCircuits.Cash.Proof.node q415 (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ q696)) q397 q671 q630 (RankCircuits.Cash.Proof.node q671 q630) q907 q626
       (@RankCircuits.Cash.Proof.aj ℝ q8 q671 q630)
     have q909 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q906 q908 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q916 := fun (q1 : ¬q4 ≤ q6) => have q256 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q255 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q265 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q256
       (Grains.Proof.pos (⟨1, 0, 0⟩) _ q257 rfl) q264 :); have q275 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q265 (RankCircuits.Cash.Proof.heqMul _ _ _ q270 q274)
       (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q268 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q262 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) :);
       have q283 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q275 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q53 rfl) q282 :); have q733 := (fun (q43 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq q44) =>
       have q315 := (RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q43 q307) q314 :); have q321 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q296 q315 q320 :);
       have q348 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q321 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q53 rfl) q347 :);
       have q410 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q348 q402 q409 :); have q434 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q410
       (Grains.Proof.pos (⟨1, 0, 0⟩) _ q257 rfl) q433 :); have q441 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q283 q434 q440 :);
       have q462 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q441 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q54 rfl) q461 :);
       have q472 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q249 q462 q471 :); have q492 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos
       (⟨1, 0, 0⟩) _ q54 rfl) q472 q491 :); have q501 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q492 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q54 rfl) q500 :);
       have q516 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q193 q501 q515 :); have q531 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos
       (⟨1, 0, 0⟩) _ q54 rfl) q516 q530 :); have q542 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q531 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q54 rfl) q541 :);
       have q608 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q542 q595 q607 :); have q613 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos
       (⟨1, 0, 0⟩) _ q54 rfl) q608 q612 :); have q633 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q613 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q53 rfl) q632 :);
       have q685 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q633 q677 q684 :); have q693 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos
       (⟨1, 0, 0⟩) _ q53 rfl) q685 q692 :); have q732 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q693 q731 (@RankCircuits.Cash.Proof.both ℝ _ q278 _ q397 q724 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q180 _ _
       (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q719 q705 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q411 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q696 _ _ (@Eq.refl Bool true)) q34) q34) :);
       (RankCircuits.Cash.Proof.hfalse q732 :) :); have q914 := (fun (q734 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q306 q28)) =>
       have q777 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q771 q734 q776 :); have q789 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q777 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q53 rfl) q788 :);
       have q796 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q789 q402 q795 :); have q809 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q796
       (Grains.Proof.pos (⟨1, 0, 0⟩) _ q257 rfl) q808 :); have q810 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q283 q809 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
       (@RankCircuits.Cash.Proof.right0 ℝ _ q429 q805 _ q278 _ q436 (@RankCircuits.Cash.Proof.aj ℝ _ q278 q805)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
       have q821 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q810 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q54 rfl) q820 :);
       have q842 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q821 q834 q841 :); have q850 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos
       (⟨1, 0, 0⟩) _ q54 rfl) q842 q849 :); have q855 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q850 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q54 rfl) q854 :);
       have q881 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q855 q871 q880 :); have q889 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos
       (⟨1, 0, 0⟩) _ q54 rfl) q881 q888 :); have q896 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q889 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q54 rfl) q895 :);
       have q903 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q769 q896 q902 :); have q904 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos
       (⟨1, 0, 0⟩) _ q54 rfl) q903 (@RankCircuits.Cash.Proof.mulR ℝ _ _ _ q163 q878 q899 _ q883 (@RankCircuits.Cash.Proof.mulR ℝ _ q799 _ q163 q816 q602 q899 q846 q610 (@RankCircuits.Cash.Proof.aj ℝ q8 q816 q602))
       (@RankCircuits.Cash.Proof.aj ℝ q8 q878 q899)) :); have q910 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q904 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q53 rfl) q909 :);
       have q911 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q749 q910 (@RankCircuits.Cash.Proof.both ℝ _ q618 q745 _ _ q619 q681 _
       (@RankCircuits.Cash.Proof.right1 ℝ _ q619 q674 q618 _ q619 q678 (@RankCircuits.Cash.Proof.azr ℝ q8 q619)) (@RankCircuits.Cash.Proof.both ℝ _ q629 q183 q671 q630 _ q681 q681 q680
       (@RankCircuits.Cash.Proof.right1 ℝ _ q625 q183 q183 q507 q681 q506 (@RankCircuits.Cash.Proof.aj ℝ q8 q625 q507)) (@RankCircuits.Cash.Proof.azl ℝ q8 q681)) (@RankCircuits.Cash.Proof.aj ℝ q8 q619 q681)) :);
       have q912 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q53 rfl) q911 q692 :); have q913 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q912 q731
       (@RankCircuits.Cash.Proof.both ℝ _ q278 _ q397 q724 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q180 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q719 q705 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q411 _ _
       (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q696 _ _ (@Eq.refl Bool true)) q34) q34) :); (RankCircuits.Cash.Proof.hfalse q913 :) :); (Or.elim (Or.imp q31 q41 (And.right (And.right q42))) q733 q914 :)
     exact Classical.byContradiction q916)
  · rw [e.minusK]
    · exact (k.kernel rfl).trans (by (set_option backward.isDefEq.respectTransparency false in
                                      let q2 := wr (Mask.portfolio s.mask (Catalog.Fork.input f))
                                      let q3 := Shape.vol (Shape.prod (Shape.Code.shape f.K) (Shape.Code.shape f.I))
                                      let q4 : ℝ := Nat.cast P.s.G
                                      let q5 := q4 ^ 60
                                      let q6 : ℝ := Nat.cast (Scale.T P.s)
                                      let q7 := q6 ^ 400
                                      let q8 := SlotList.total (Catalog.Fork.src f) (Db.rkey p)
                                      let q9 := Shape.vol (Catalog.Fork.shape f)
                                      have q10 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                      have q11 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q10
                                      have q12 := Grains.Proof.lower _ _ _ q11 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                      have q13 := Grains.Proof.lower _ _ _ q12 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                      have q14 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                      have q15 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                      have q16 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q13 q14) (Grains.Proof.head _ _ _ _ q15)
                                      have q17 := Grains.Proof.lower _ _ _ q16 (@Grains.Proof.head _ q6 1000000 _ (@Grains.Proof.tail q4 _ 64 _ q15))
                                      have q18 := Grains.Proof.pre_pos _ 400 _ q17 Grains.Proof.eps_pos
                                      have q19 := Grains.Proof.pre_pos _ 60 _ (Grains.Proof.lower _ _ _ q13 q14) Grains.Proof.eps_pos
                                      let q20 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                      have q21 := @RankCircuits.Cash.Proof.certify _ q20 RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q9 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q9)
                                        (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) v
                                      have q22 := Grains.Proof.step _ _ _ q16 (@Grains.Proof.head _ q6 1000000 _ (@Grains.Proof.tail q4 _ 64 _ q15)) 400 400 _ 0 _ _ (Grains.Proof.nil q6) rfl
                                      let q23 := RankCircuits.Cash.Proof.pre q6 400 RankCircuits.Cash.Proof.eps
                                      have q24 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q13 q14) (Grains.Proof.head _ _ _ _ q15) 1 1 _ 0 q23 q23 q22 rfl
                                      let q25 : ℝ := Nat.cast P.s.M
                                      let q26 := RankCircuits.Cash.Proof.pre q25 1 q23
                                      have q27 := Grains.Proof.step _ _ _ q13 q14 0 59 _ 59 q26 q26 q24 rfl
                                      let q28 := RankCircuits.Cash.Proof.pre q4 59 q26
                                      have q29 := Grains.Proof.step _ _ _ q12 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 1888 q26 q28 q27 rfl
                                      have q30 := Grains.Proof.step _ _ _ q11 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 60416 q26 q28 q29 rfl
                                      have q31 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q10 0 0 _ 60416 q26 q28 q30 rfl
                                      let q32 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q28
                                      have q33 := Grains.Proof.repay 1000000 60416 13 q26 q28 (RankCircuits.Cash.Proof.node q32 (RankCircuits.Cash.Proof.leaf
                                        ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q26)) (Grains.Proof.b_one 1000000 rfl) q31 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                      have q34 := @RankCircuits.Cash.Proof.hpos ℝ q20 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                      have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                        (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q20 q28) rfl
                                      have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                        (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q20 q26) rfl
                                      let q37 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q26
                                      have q38 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q28) q37
                                      have q39 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q35 q36 q38
                                      have q40 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q33 q34 q39
                                      have q41 := Grains.Proof.pre_pos _ 59 _ (Grains.Proof.lower _ _ _ q13 q14) (Grains.Proof.pre_pos _ 1 _ q16 q18)
                                      have q42 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q41 rfl
                                      have q43 := @RankCircuits.Cash.Proof.aLeaf ℝ q20 q28 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                        (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                      have q44 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q43 (@RankCircuits.Cash.Proof.aj ℝ q20 q32 q37)
                                      have q45 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q40 q42 q44
                                      let q46 := RankCircuits.Cash.Proof.pre q9 1 RankCircuits.Cash.Proof.eps
                                      have q47 := RankCircuits.Cash.Proof.preR q6 _ _ _ 400 (@RankCircuits.Cash.Proof.epsR ℝ q20 q46)
                                      have q48 := RankCircuits.Cash.Proof.preR q4 _ _ _ 59 (RankCircuits.Cash.Proof.preR q25 _ _ _ 1 q47)
                                      have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
                                      have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q25 _ _ _ 1 q47) rfl
                                      let q51 := RankCircuits.Cash.Proof.pre q6 400 q46
                                      let q52 := RankCircuits.Cash.Proof.pre q25 1 q51
                                      let q53 := RankCircuits.Cash.Proof.pre q4 59 q52
                                      let q54 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q53
                                      let q55 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q52
                                      have q56 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q49 q50 (@RankCircuits.Cash.Proof.aj ℝ q20 q54 q55)
                                      have q57 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q21 q45 q56
                                      have q58 := Grains.Proof.pre_pos _ 1 _ (Grains.Proof.lower _ _ _ q13 q14) Grains.Proof.eps_pos
                                      let q59 := RankCircuits.Cash.Proof.pre q5⁻¹ 1 RankCircuits.Cash.Proof.eps
                                      have q60 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q20 q59)
                                      have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 (@Eq.refl Bool true)
                                      have q62 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q20 q3) (@RankCircuits.Cash.Proof.normAtom ℝ q20 (q5⁻¹)) q61
                                      have q63 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q20 q3 q5) q62
                                      have q64 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q20 q2) q63 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                      let q65 := RankCircuits.Cash.Proof.pre q7⁻¹ 1 RankCircuits.Cash.Proof.eps
                                      have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q20 q65) (@Eq.refl Bool true)
                                      have q67 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q20) (@RankCircuits.Cash.Proof.normAtom ℝ q20 (q7⁻¹)) q66
                                      have q68 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q20 1 q7) q67
                                      have q69 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q64 q68 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      let q70 := RankCircuits.Cash.Proof.pre q4⁻¹ 1 RankCircuits.Cash.Proof.eps
                                      have q71 := RankCircuits.Cash.Proof.preL q9 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q20 q70)
                                      have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q71 rfl
                                      have q73 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q20 q9) (@RankCircuits.Cash.Proof.normAtom ℝ q20 (q4⁻¹)) q72
                                      have q74 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q20 q9 q4) q73
                                      have q75 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q20 (q25⁻¹)) q74 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have q76 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q20 q8) q75 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have q77 := @RankCircuits.Cash.Proof.azl ℝ q20 RankCircuits.Cash.Proof.z
                                      let q78 := RankCircuits.Cash.Proof.pre q8 1 RankCircuits.Cash.Proof.eps
                                      have q79 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q78 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      let q80 := RankCircuits.Cash.Proof.pre q25⁻¹ 1 RankCircuits.Cash.Proof.eps
                                      have q81 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q80 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      let q82 := RankCircuits.Cash.Proof.pre q9 1 q70
                                      have q83 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q82 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q84 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q81 q83 q77
                                      have q85 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q79 q84 q77
                                      have q86 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q69 (RankCircuits.Cash.Proof.normNeg _ _ _ q76 q85) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                                        (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                      have q88 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q78 RankCircuits.Cash.Proof.eps q78 400 (@RankCircuits.Cash.Proof.epsR ℝ q20 q78)
                                      have q89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q88 (@Eq.refl Bool true)
                                      let q90 := RankCircuits.Cash.Proof.pre q3 1 q59
                                      have q91 := RankCircuits.Cash.Proof.preR q6 _ _ _ 400 (@RankCircuits.Cash.Proof.epsR ℝ q20 q90)
                                      have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q91 (@Eq.refl Bool true)
                                      let q93 := RankCircuits.Cash.Proof.pre q6 400 q78
                                      let q94 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q93
                                      let q95 := RankCircuits.Cash.Proof.pre q6 400 q90
                                      let q96 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q95
                                      have q97 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q89 q92 (@RankCircuits.Cash.Proof.aj ℝ q20 q94 q96)
                                      let q98 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                                      have q99 := RankCircuits.Cash.Proof.preR q6 _ _ _ 400 (@RankCircuits.Cash.Proof.epsR ℝ q20 q98)
                                      have q100 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q99 (@Eq.refl Bool true)
                                      let q101 := RankCircuits.Cash.Proof.pre q6 400 q98
                                      have q102 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.node q94 q96) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q101)
                                      have q103 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q97 q100 q102
                                      have q104 := RankCircuits.Cash.Proof.preR q6 _ _ _ 400 (@RankCircuits.Cash.Proof.epsR ℝ q20 q80)
                                      have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q104 rfl
                                      have q106 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q82 RankCircuits.Cash.Proof.eps q82 400 (@RankCircuits.Cash.Proof.epsR ℝ q20 q82)
                                      have q107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q106 (@Eq.refl Bool true)
                                      let q108 := RankCircuits.Cash.Proof.pre q6 400 q80
                                      let q109 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q108
                                      let q110 := RankCircuits.Cash.Proof.pre q6 400 q82
                                      let q111 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q110
                                      have q112 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q105 q107 (@RankCircuits.Cash.Proof.aj ℝ q20 q109 q111)
                                      have q113 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q65 RankCircuits.Cash.Proof.eps q65 400 (@RankCircuits.Cash.Proof.epsR ℝ q20 q65)
                                      have q114 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q113 (@Eq.refl Bool true)
                                      let q115 := RankCircuits.Cash.Proof.pre q6 400 q65
                                      let q116 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q115
                                      have q117 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.node q109 q111) q116
                                      have q118 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q112 q114 q117
                                      have q119 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q103 q118 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have q121 := @RankCircuits.Cash.Proof.epsL ℝ q20 RankCircuits.Cash.Proof.eps
                                      have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 1 1 q121) rfl
                                      have q123 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q6 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q6)) q122
                                      have q124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 2 1 q121) rfl
                                      have q125 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q123 (@RankCircuits.Cash.Proof.normAtom ℝ q20 q6) q124
                                      have q126 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 3 3 q121) rfl
                                      have q127 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q125 q126
                                      have q128 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 6 6 q121) rfl
                                      have q129 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q127 q128
                                      have q130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 12 12 q121) rfl
                                      have q131 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q129 q130
                                      have q132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 24 1 q121) rfl
                                      have q133 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q131 (@RankCircuits.Cash.Proof.normAtom ℝ q20 q6) q132
                                      have q134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 25 25 q121) rfl
                                      have q135 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q133 q134
                                      have q136 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 50 50 q121) rfl
                                      have q137 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q135 q136
                                      have q138 := RankCircuits.Cash.Proof.preB q6 _ _ _ 100 100 q121
                                      have q139 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q138 rfl
                                      have q140 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q137 q139
                                      have q141 := RankCircuits.Cash.Proof.preB q6 _ _ _ 200 200 q121
                                      have q142 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q141 rfl
                                      have q143 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q140 q142
                                      have q144 := RankCircuits.Cash.Proof.preL q6 _ _ _ 400 (@RankCircuits.Cash.Proof.epsL ℝ q20 q65)
                                      have q145 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q144 rfl
                                      have q146 := @RankCircuits.Cash.Proof.ajs ℝ q20 q116 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                      let q147 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q23
                                      let q148 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q65
                                      have q149 := Grains.Proof.invert q7 q147 q148 q116 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q116) q143 (@RankCircuits.Cash.Proof.normAtom ℝ q20
                                        (q7⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q18 rfl) q145 q146
                                      have q150 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q121 rfl
                                      have q151 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q20 q115) (@Eq.refl Bool true)
                                      have q152 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q115)
                                      have q153 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q150 q151 q152
                                      have q155 := @RankCircuits.Cash.Proof.epsL ℝ q20 (RankCircuits.Cash.Proof.pre q4 60 RankCircuits.Cash.Proof.eps)
                                      have q156 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q155 rfl
                                      have q157 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q93 RankCircuits.Cash.Proof.eps q93 60 (@RankCircuits.Cash.Proof.epsR ℝ q20 q93)
                                      have q158 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q157 (@Eq.refl Bool true)
                                      have q159 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q95 RankCircuits.Cash.Proof.eps q95 60 (@RankCircuits.Cash.Proof.epsR ℝ q20 q95)
                                      have q160 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q159 (@Eq.refl Bool true)
                                      let q161 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 60 q93)
                                      let q162 := RankCircuits.Cash.Proof.pre q4 60 q95
                                      let q163 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q162
                                      have q164 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q158 q160 (@RankCircuits.Cash.Proof.aj ℝ q20 q161 q163)
                                      have q165 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q101 RankCircuits.Cash.Proof.eps q101 60 (@RankCircuits.Cash.Proof.epsR ℝ q20 q101)
                                      have q166 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q165 (@Eq.refl Bool true)
                                      let q167 := RankCircuits.Cash.Proof.node q161 q163
                                      let q168 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 60 q101)
                                      have q169 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q164 q166 (@RankCircuits.Cash.Proof.ajs ℝ q20 q167 q168)
                                      have q170 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q156 q169 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have q171 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q108 RankCircuits.Cash.Proof.eps q108 60 (@RankCircuits.Cash.Proof.epsR ℝ q20 q108)
                                      have q172 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q171 (@Eq.refl Bool true)
                                      have q173 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q110 RankCircuits.Cash.Proof.eps q110 60 (@RankCircuits.Cash.Proof.epsR ℝ q20 q110)
                                      have q174 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q173 (@Eq.refl Bool true)
                                      let q175 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 60 q108)
                                      let q176 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 60 q110)
                                      have q177 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q172 q174 (@RankCircuits.Cash.Proof.ajs ℝ q20 q175 q176)
                                      have q178 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q170 q177 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have q180 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 2 1 q121) rfl
                                      have q181 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 1 1 q121) rfl
                                      have q182 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q4 _ (@RankCircuits.Cash.Proof.normAtom ℝ q20 q4)) q181
                                      have q183 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q182 (@RankCircuits.Cash.Proof.normAtom ℝ q20 q4) q180
                                      have q184 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 3 3 q121) rfl
                                      have q185 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q183 q184
                                      have q186 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 6 1 q121) rfl
                                      have q187 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q185 (@RankCircuits.Cash.Proof.normAtom ℝ q20 q4) q186
                                      have q188 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 7 7 q121) rfl
                                      have q189 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q187 q188
                                      have q190 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 14 1 q121) rfl
                                      have q191 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q189 (@RankCircuits.Cash.Proof.normAtom ℝ q20 q4) q190
                                      have q192 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 15 15 q121) rfl
                                      have q193 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q191 q192
                                      have q194 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 30 30 q121) rfl
                                      have q195 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q193 q194
                                      have q196 := RankCircuits.Cash.Proof.preL q4 _ _ _ 60 (@RankCircuits.Cash.Proof.epsL ℝ q20 q59)
                                      have q197 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q196 rfl
                                      have q198 := @RankCircuits.Cash.Proof.ajs ℝ q20 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 60 q59)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                      have q199 := Grains.Proof.invert _ _ _ _ _ q195 (@RankCircuits.Cash.Proof.normAtom ℝ q20 (q5⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q19 rfl) q197 q198
                                      have q200 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q59 RankCircuits.Cash.Proof.eps q59 1 (@RankCircuits.Cash.Proof.epsR ℝ q20 q59)
                                      let q201 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
                                      have q202 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q59 q201 q90 400 q200
                                      have q203 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q4 _ _ _ 60 q202) rfl
                                      let q204 := RankCircuits.Cash.Proof.pre q6 400 q201
                                      have q205 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q20 q204) (@Eq.refl Bool true)
                                      let q206 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q204
                                      let q207 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q162
                                      have q208 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q205 q203 (@RankCircuits.Cash.Proof.aj ℝ q20 q206 q207)
                                      let q209 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 60 RankCircuits.Cash.Proof.eps)
                                      have q210 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q162 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q211 := @RankCircuits.Cash.Proof.left1 ℝ _ q161 q163 q207 RankCircuits.Cash.Proof.z q161 q210 (@RankCircuits.Cash.Proof.azr ℝ q20 q161)
                                      let q212 := RankCircuits.Cash.Proof.node q168 q161
                                      have q213 := @RankCircuits.Cash.Proof.left1 ℝ _ q168 q167 q207 q161 q212 q211 (@RankCircuits.Cash.Proof.aj ℝ q20 q168 q161)
                                      let q214 := RankCircuits.Cash.Proof.node q206 q209
                                      have q215 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q20 q209 q206) q213 (@RankCircuits.Cash.Proof.aj ℝ q20 q214 q212)
                                      have q216 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.node q214 q212) (RankCircuits.Cash.Proof.node q176 q175)
                                      have q217 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q215 q216
                                      have q219 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 60 1 q121) rfl
                                      have q220 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q204 RankCircuits.Cash.Proof.eps q204 1 (@RankCircuits.Cash.Proof.epsR ℝ q20 q204)
                                      have q221 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q220 (@Eq.refl Bool true)
                                      let q222 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 1 q204)
                                      let q223 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 61 RankCircuits.Cash.Proof.eps)
                                      have q224 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q221 q219 (@RankCircuits.Cash.Proof.ajs ℝ q20 q222 q223)
                                      have q225 := RankCircuits.Cash.Proof.preB q4 _ _ _ 60 1 (@RankCircuits.Cash.Proof.epsR ℝ q20 q101)
                                      have q226 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q225 rfl
                                      have q227 := RankCircuits.Cash.Proof.preB q4 _ _ _ 60 1 (@RankCircuits.Cash.Proof.epsR ℝ q20 q93)
                                      have q228 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q227 rfl
                                      let q229 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 61 q101)
                                      let q230 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 61 q93)
                                      have q231 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q226 q228 (@RankCircuits.Cash.Proof.aj ℝ q20 q229 q230)
                                      let q232 := RankCircuits.Cash.Proof.node q223 q222
                                      let q233 := RankCircuits.Cash.Proof.node q229 q230
                                      have q234 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q224 q231 (@RankCircuits.Cash.Proof.ajs ℝ q20 q232 q233)
                                      have q235 := RankCircuits.Cash.Proof.preB q4 _ _ _ 60 1 (@RankCircuits.Cash.Proof.epsR ℝ q20 q110)
                                      have q236 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q235 rfl
                                      have q237 := RankCircuits.Cash.Proof.preB q4 _ _ _ 60 1 (@RankCircuits.Cash.Proof.epsR ℝ q20 q108)
                                      have q238 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q237 rfl
                                      let q239 := RankCircuits.Cash.Proof.pre q4 61 q110
                                      let q240 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q239
                                      let q241 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 61 q108)
                                      have q242 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q236 q238 (@RankCircuits.Cash.Proof.aj ℝ q20 q240 q241)
                                      let q243 := RankCircuits.Cash.Proof.node q233 q232
                                      let q244 := RankCircuits.Cash.Proof.node q240 q241
                                      have q245 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q234 q242 (@RankCircuits.Cash.Proof.ajs ℝ q20 q243 q244)
                                      have q247 := RankCircuits.Cash.Proof.preR q9 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q20 q70)
                                      have q248 := @RankCircuits.Cash.Proof.preB ℝ _ q4 q70 q51 q110 1 60 (RankCircuits.Cash.Proof.preR q6 _ _ _ 400 q247)
                                      have q249 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q248 rfl
                                      let q250 := RankCircuits.Cash.Proof.pre q4 60 q51
                                      have q251 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q20 q250) (@Eq.refl Bool true)
                                      let q252 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q250
                                      let q253 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q239
                                      have q254 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q251 q249 (@RankCircuits.Cash.Proof.ajs ℝ q20 q252 q253)
                                      have q255 := RankCircuits.Cash.Proof.preL q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q20 q70)
                                      have q256 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q255 rfl
                                      have q257 := @RankCircuits.Cash.Proof.ajs ℝ q20 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 1 q70)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                      have q258 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q20 q4) (@RankCircuits.Cash.Proof.normAtom ℝ q20 (q4⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q58 rfl) q256 q257
                                      have q259 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q239 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q260 := @RankCircuits.Cash.Proof.left0 ℝ _ q240 q241 q253 RankCircuits.Cash.Proof.z q241 q259 (@RankCircuits.Cash.Proof.azl ℝ q20 q241)
                                      let q261 := RankCircuits.Cash.Proof.node q241 q252
                                      have q262 := @RankCircuits.Cash.Proof.right0 ℝ _ q253 q252 q244 q241 q261 q260 (@RankCircuits.Cash.Proof.aj ℝ q20 q241 q252)
                                      have q263 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q262 (@RankCircuits.Cash.Proof.aj ℝ q20 q261 q243)
                                      have q265 := Grains.Proof.pre_pos _ 1 _ q16 Grains.Proof.eps_pos
                                      have q266 := @RankCircuits.Cash.Proof.preR ℝ _ q25 q51 RankCircuits.Cash.Proof.eps q51 1 (@RankCircuits.Cash.Proof.epsR ℝ q20 q51)
                                      let q267 := RankCircuits.Cash.Proof.pre q25 1 RankCircuits.Cash.Proof.eps
                                      have q268 := @RankCircuits.Cash.Proof.preL ℝ _ q4 q51 q267 q52 60 q266
                                      have q269 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q268 (@Eq.refl Bool true)
                                      have q270 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q4 q108 q267 _ 61 (@RankCircuits.Cash.Proof.preR ℝ _ q25 q108 _ q108 1
                                        (@RankCircuits.Cash.Proof.epsR ℝ q20 q108))) rfl
                                      let q271 := RankCircuits.Cash.Proof.pre q4 61 (RankCircuits.Cash.Proof.pre q25 1 q108)
                                      let q272 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q271
                                      let q273 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 60 q52)
                                      have q274 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q270 q269 (@RankCircuits.Cash.Proof.ajs ℝ q20 q272 q273)
                                      have q275 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q4 q101 q267 _ 61 (@RankCircuits.Cash.Proof.preR ℝ _ q25 q101 _ q101 1
                                        (@RankCircuits.Cash.Proof.epsR ℝ q20 q101))) rfl
                                      have q276 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q4 q93 q267 _ 61 (@RankCircuits.Cash.Proof.preR ℝ _ q25 q93 _ q93 1
                                        (@RankCircuits.Cash.Proof.epsR ℝ q20 q93))) rfl
                                      let q277 := RankCircuits.Cash.Proof.pre q25 1 q101
                                      let q278 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 61 q277)
                                      let q279 := RankCircuits.Cash.Proof.pre q25 1 q93
                                      let q280 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 61 q279)
                                      have q281 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q275 q276 (@RankCircuits.Cash.Proof.aj ℝ q20 q278 q280)
                                      have q282 := RankCircuits.Cash.Proof.preL q4 _ _ _ 61 (@RankCircuits.Cash.Proof.epsL ℝ q20 q267)
                                      have q283 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q282 rfl
                                      have q284 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q4 q204 q267 _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q25 q204 _ q204 1
                                        (@RankCircuits.Cash.Proof.epsR ℝ q20 q204))) rfl
                                      let q285 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 61 q267)
                                      let q286 := RankCircuits.Cash.Proof.pre q25 1 q204
                                      let q287 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 1 q286)
                                      have q288 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q283 q284 (@RankCircuits.Cash.Proof.ajs ℝ q20 q285 q287)
                                      have q289 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q281 q288 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have q290 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q274 q289 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                      have q292 := RankCircuits.Cash.Proof.preL q25 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q20 q80)
                                      have q293 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q292 rfl
                                      have q294 := @RankCircuits.Cash.Proof.ajs ℝ q20 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 1 q80)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                      have q295 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q20 q25) (@RankCircuits.Cash.Proof.normAtom ℝ q20 (q25⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q265 rfl) q293 q294
                                      let q296 := RankCircuits.Cash.Proof.pre q4 61 q23
                                      have q297 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q20 q296) (@Eq.refl Bool true)
                                      have q298 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q4 _ q23 _ 61 (@RankCircuits.Cash.Proof.preL ℝ _ q25 q80 q23 q108 1 q104)) rfl
                                      let q299 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q296
                                      let q300 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q271
                                      have q301 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q297 q298 (@RankCircuits.Cash.Proof.ajs ℝ q20 q299 q300)
                                      have q302 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q271 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q303 := @RankCircuits.Cash.Proof.right0 ℝ _ q300 q299 q272 RankCircuits.Cash.Proof.z q299 q302 (@RankCircuits.Cash.Proof.azl ℝ q20 q299)
                                      let q304 := RankCircuits.Cash.Proof.node q273 q299
                                      have q305 := @RankCircuits.Cash.Proof.left1 ℝ _ q273 q272 (RankCircuits.Cash.Proof.node q300 q299) q299 q304 q303 (@RankCircuits.Cash.Proof.aj ℝ q20 q273 q299)
                                      have q306 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q278 q280) (RankCircuits.Cash.Proof.node q287 q285)) q304
                                      have q307 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q305 q306
                                      have q309 := RankCircuits.Cash.Proof.preB q4 _ _ _ 1 60 (@RankCircuits.Cash.Proof.epsL ℝ q20 q23)
                                      have q310 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q309 rfl
                                      have q311 := @RankCircuits.Cash.Proof.preB ℝ _ q4 RankCircuits.Cash.Proof.eps q52 q52 1 59 (@RankCircuits.Cash.Proof.epsL ℝ q20 q52)
                                      have q312 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q311 (@Eq.refl Bool true)
                                      have q313 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q310 q312 (@RankCircuits.Cash.Proof.ajs ℝ q20 q299 q273)
                                      have q314 := @RankCircuits.Cash.Proof.preB ℝ _ q4 RankCircuits.Cash.Proof.eps q277 q277 1 60 (@RankCircuits.Cash.Proof.epsL ℝ q20 q277)
                                      have q315 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q314 (@Eq.refl Bool true)
                                      have q316 := @RankCircuits.Cash.Proof.preB ℝ _ q4 RankCircuits.Cash.Proof.eps q279 q279 1 60 (@RankCircuits.Cash.Proof.epsL ℝ q20 q279)
                                      have q317 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q316 (@Eq.refl Bool true)
                                      have q318 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q315 q317 (@RankCircuits.Cash.Proof.aj ℝ q20 q278 q280)
                                      have q319 := RankCircuits.Cash.Proof.preB q4 _ _ _ 1 60 (@RankCircuits.Cash.Proof.epsL ℝ q20 q267)
                                      have q320 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q319 rfl
                                      have q321 := @RankCircuits.Cash.Proof.preL ℝ _ q4 RankCircuits.Cash.Proof.eps q286 q286 1 (@RankCircuits.Cash.Proof.epsL ℝ q20 q286)
                                      have q322 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q321 (@Eq.refl Bool true)
                                      have q323 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q320 q322 (@RankCircuits.Cash.Proof.ajs ℝ q20 q285 q287)
                                      have q324 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q318 q323 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have q325 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q313 q324 (@RankCircuits.Cash.Proof.ajs ℝ _ q304 _)
                                      have q327 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q328 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q20 q9) q327
                                      have q329 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q201) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q46)
                                      have q330 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q20 q3) q328 q329
                                      have q331 := @Shape.vol_eq_of_iso P.g (SlotList.bundle (Catalog.tokens P.C) (SlotList.ofFamily f.arg)) (Shape.prod (Shape.Code.shape f.K) (Shape.Code.shape f.I)) f.e
                                      have q332 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q330 q331
                                      have q333 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q201 RankCircuits.Cash.Proof.eps q201 400 (@RankCircuits.Cash.Proof.epsR ℝ q20 q201)
                                      have q334 := @RankCircuits.Cash.Proof.preR ℝ _ q25 q201 q23 q204 1 q333
                                      have q335 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q334 (@Eq.refl Bool true)
                                      have q336 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q25 _ _ _ 1 q47) rfl
                                      let q337 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q52
                                      have q338 := @RankCircuits.Cash.Proof.ajs ℝ q20 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q286) q337
                                      have q339 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q335 q336 q338
                                      let q340 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 60 q279)
                                      let q341 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 60 q277)
                                      let q342 := RankCircuits.Cash.Proof.node q337 q340
                                      have q343 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q20 q340 q337) (@RankCircuits.Cash.Proof.aj ℝ q20 q341 q342)
                                      have q344 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q286 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      let q345 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 60 q267)
                                      have q346 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q344 (@RankCircuits.Cash.Proof.azr ℝ q20 q345)
                                      let q347 := RankCircuits.Cash.Proof.node q341 q342
                                      have q348 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q343 q346 (@RankCircuits.Cash.Proof.aj ℝ q20 q347 q345)
                                      let q349 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 60 q23)
                                      let q350 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q53
                                      have q351 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.node q349 q350) (RankCircuits.Cash.Proof.node q347 q345)
                                      have q352 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q348 q351
                                      have q354 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q355 := @RankCircuits.Cash.Proof.right1 ℝ _ q349 q350 q54 RankCircuits.Cash.Proof.z q349 q354 (@RankCircuits.Cash.Proof.azr ℝ q20 q349)
                                      have q356 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q357 := @RankCircuits.Cash.Proof.right0 ℝ _ q337 q340 q55 RankCircuits.Cash.Proof.z q340 q356 (@RankCircuits.Cash.Proof.azl ℝ q20 q340)
                                      let q358 := RankCircuits.Cash.Proof.node q341 q340
                                      have q359 := @RankCircuits.Cash.Proof.right1 ℝ _ q341 q342 q55 q340 q358 q357 (@RankCircuits.Cash.Proof.aj ℝ q20 q341 q340)
                                      have q360 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q359 (@RankCircuits.Cash.Proof.aj ℝ q20 q358 q345)
                                      have q361 := @RankCircuits.Cash.Proof.aj ℝ q20 q349 (RankCircuits.Cash.Proof.node q358 q345)
                                      have q362 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q355 q360 q361
                                      have q364 := RankCircuits.Cash.Proof.preL q4 _ _ _ 60 (@RankCircuits.Cash.Proof.epsL ℝ q20 q279)
                                      have q365 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q364 rfl
                                      have q366 := RankCircuits.Cash.Proof.preL q4 _ _ _ 60 (@RankCircuits.Cash.Proof.epsL ℝ q20 q277)
                                      have q367 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q366 rfl
                                      have q368 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q365 q367 (@RankCircuits.Cash.Proof.ajs ℝ q20 q340 q341)
                                      have q369 := RankCircuits.Cash.Proof.preL q4 _ _ _ 60 (@RankCircuits.Cash.Proof.epsL ℝ q20 q267)
                                      have q370 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q369 rfl
                                      have q371 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q368 q370 (@RankCircuits.Cash.Proof.aj ℝ q20 q358 q345)
                                      have q372 := RankCircuits.Cash.Proof.preL q4 _ _ _ 60 (@RankCircuits.Cash.Proof.epsL ℝ q20 q23)
                                      have q373 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q372 rfl
                                      have q374 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q373 q371 q361
                                      have q376 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q98 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      let q377 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q98
                                      let q378 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q98
                                      have q379 := @RankCircuits.Cash.Proof.normNeg ℝ _ q2 q377 q378 (@RankCircuits.Cash.Proof.normAtom ℝ q20 q2) q376
                                      let q380 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q78
                                      have q381 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q20 q8) q379 (@RankCircuits.Cash.Proof.aj ℝ q20 q380 q378)
                                      have q382 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q98 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      let q383 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q78
                                      have q384 := @RankCircuits.Cash.Proof.both ℝ _ q380 q378 q383 q377 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q79 q382 q77
                                      have q385 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q78 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q386 := @RankCircuits.Cash.Proof.both ℝ _ q383 q377 q380 q378 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q385 q376 q77
                                      let q387 := q8 - q2
                                      let q388 := -q387
                                      let q389 := RankCircuits.Cash.Proof.node q380 q378
                                      have q390 := @RankCircuits.Cash.Proof.normNeg ℝ _ q388 (RankCircuits.Cash.Proof.node q383 q377) q389 (RankCircuits.Cash.Proof.normNeg _ _ _ q381 q384) q386
                                      let q391 := |q387|
                                      let q392 := RankCircuits.Cash.Proof.pre q391 1 RankCircuits.Cash.Proof.eps
                                      let q393 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q392
                                      have q394 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q20 q391) q390 (@RankCircuits.Cash.Proof.ajs ℝ q20 q393 q389)
                                      let q395 := |q387|
                                      have q396 := @And.right (0 ≤ q395) (q387 ≤ q395 ∧ q388 ≤ q395 ∧ (q395 = q387 ∨ q395 = q388)) (@RankCircuits.Cash.Rules.abs_rule ℝ q20 q387)
                                      have q397 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q394 (And.left (And.right q396))
                                      have q398 := Grains.Proof.pos (⟨1, 0, 0⟩) _ (Grains.Proof.pre_pos _ 1 _ q16 q18) rfl
                                      have q399 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q392 RankCircuits.Cash.Proof.eps q392 400 (@RankCircuits.Cash.Proof.epsR ℝ q20 q392)
                                      let q400 := RankCircuits.Cash.Proof.pre q6 400 q392
                                      have q401 := @RankCircuits.Cash.Proof.preR ℝ _ q25 q392 q23 q400 1 q399
                                      have q402 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q401 (@Eq.refl Bool true)
                                      have q403 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q25 _ _ _ 1 q88) rfl
                                      have q404 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q25 _ _ _ 1 q99) rfl
                                      let q405 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q279
                                      let q406 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q277
                                      have q407 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q403 q404 (@RankCircuits.Cash.Proof.aj ℝ q20 q405 q406)
                                      let q408 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 1 q400)
                                      have q409 := @RankCircuits.Cash.Proof.ajs ℝ q20 (RankCircuits.Cash.Proof.node q405 q406) q408
                                      have q410 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q407 q402 q409
                                      have q411 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q397 q398 q410
                                      let q412 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q23
                                      have q413 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q279 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q414 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q277 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q415 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q279) (RankCircuits.Cash.Proof.leaf
                                        ⟨1, 0, 0⟩ q277) q405 q406 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q413 q414 q77
                                      let q416 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q267
                                      have q417 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q415 (@RankCircuits.Cash.Proof.azl ℝ q20 q416)
                                      have q418 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.node q412 q408) q416
                                      have q419 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q20 q412 q408) q417 q418
                                      have q421 := RankCircuits.Cash.Proof.preB q6 _ _ _ 400 400 q121
                                      have q422 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q421 rfl
                                      have q423 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q25 q400 q23 _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q6 q392 _ q392 400 400
                                        (@RankCircuits.Cash.Proof.epsR ℝ q20 q392))) rfl
                                      let q424 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q6 800 RankCircuits.Cash.Proof.eps)
                                      let q425 := RankCircuits.Cash.Proof.pre q25 1 (RankCircuits.Cash.Proof.pre q6 800 q392)
                                      let q426 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q425
                                      have q427 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q422 q423 (@RankCircuits.Cash.Proof.aj ℝ q20 q424 q426)
                                      have q428 := RankCircuits.Cash.Proof.preL q25 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q20 q23)
                                      have q429 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q428 rfl
                                      have q430 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q427 q429 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have q432 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q392 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      let q433 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q392
                                      have q434 := @RankCircuits.Cash.Proof.normNeg ℝ _ q391 q393 q433 (@RankCircuits.Cash.Proof.normAtom ℝ q20 q391) q432
                                      have q435 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q68 q434 (@RankCircuits.Cash.Proof.aj ℝ q20 q148 q433)
                                      have q436 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q435 en
                                      have q437 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q399 rfl
                                      have q438 := @RankCircuits.Cash.Proof.ajs ℝ q20 q116 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q400)
                                      have q439 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q114 q437 q438
                                      have q440 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q436 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q18 rfl) q439
                                      have q441 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q440 (RankCircuits.Cash.Proof.heqMul _ _ _ q149 q153) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
                                        (@RankCircuits.Cash.Proof.left1 ℝ _ _ q116 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q115 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                      have q442 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q20 q26) rfl
                                      have q443 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q25 q400 q23 _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q6 q392 _ q392 400 400
                                        (@RankCircuits.Cash.Proof.epsR ℝ q20 q392))) rfl
                                      let q444 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q425
                                      have q445 := @RankCircuits.Cash.Proof.ajs ℝ q20 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q26) q444
                                      have q446 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q442 q443 q445
                                      have q447 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q441 q398 q446
                                      have q448 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q425 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q449 := @RankCircuits.Cash.Proof.left1 ℝ _ q424 q426 q444 RankCircuits.Cash.Proof.z q424 q448 (@RankCircuits.Cash.Proof.azr ℝ q20 q424)
                                      have q450 := @RankCircuits.Cash.Proof.aLeaf ℝ q20 q26 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                      have q451 := @RankCircuits.Cash.Proof.aj ℝ q20 q424 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q26)
                                      have q452 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q449 q450 q451
                                      have q454 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q421 rfl
                                      have q455 := RankCircuits.Cash.Proof.preR q25 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q20 q23)
                                      have q456 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q455 rfl
                                      have q457 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q454 q456 q451
                                      have q459 := Grains.Proof.step _ _ _ q16 (@Grains.Proof.head q25 q6 1000000 _ (@Grains.Proof.tail q4 q25 64 _ q15)) 0 400 _ 400 _ _ (Grains.Proof.nil q6) rfl
                                      have q460 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q13 q14) (Grains.Proof.head _ _ _ _ q15) 1 0 _ 399999999 RankCircuits.Cash.Proof.eps q23 q459 rfl
                                      have q461 := Grains.Proof.step _ _ _ q13 q14 0 0 _ 25599999936 q267 q23 q460 rfl
                                      have q462 := Grains.Proof.step _ _ _ q12 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                        (Scale.grain P.s))))) 0 0 _ 819199997952 q267 q23 q461 rfl
                                      have q463 := Grains.Proof.step _ _ _ q11 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 26214399934464 q267 q23 q462 rfl
                                      have q464 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q10 0 0 _ 26214399934464 q267 q23 q463 rfl
                                      have q465 := Grains.Proof.repay 1000000 26214399934464 13 q267 q23 (RankCircuits.Cash.Proof.node q147 (RankCircuits.Cash.Proof.leaf
                                        ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q267)) (Grains.Proof.b_one 1000000 rfl) q464 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ q147)
                                      have q466 := @RankCircuits.Cash.Proof.hpos ℝ q20 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                      have q467 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                        (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q20 q23) rfl
                                      have q468 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                        (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q20 q267) rfl
                                      let q469 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q267
                                      have q470 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q23) q469
                                      have q471 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q467 q468 q470
                                      have q472 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q465 q466 q471
                                      have q473 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q18 rfl
                                      have q474 := @RankCircuits.Cash.Proof.aLeaf ℝ q20 q23 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                        (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                      have q475 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q474 (@RankCircuits.Cash.Proof.aj ℝ q20 q147 q469)
                                      have q476 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q472 q473 q475
                                      have q478 := fun (q1 : ¬q2 + q3 / q5 + 1 / q7 ≤ q8 + Scale.slack P.s q9) => have q87 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q86
                                        (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q120 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q87 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q18 rfl) q119 :);
                                        have q154 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q120 (RankCircuits.Cash.Proof.heqMul _ _ _ q149 q153) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                        (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.left1 ℝ _ _ q116 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q115 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
                                        (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q179 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q154 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q19 rfl) q178 :);
                                        have q218 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q179 (RankCircuits.Cash.Proof.heqMul _ _ _ q199 q208) q217 :);
                                        have q246 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q218 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q58 rfl) q245 :);
                                        have q264 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q246 (RankCircuits.Cash.Proof.heqMul _ _ _ q258 q254) q263 :);
                                        have q291 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q264 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q265 rfl) q290 :);
                                        have q308 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q291 (RankCircuits.Cash.Proof.heqMul _ _ _ q295 q301) q307 :);
                                        have q326 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q58 rfl) q308 q325 :); have q353 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q326
                                        (RankCircuits.Cash.Proof.heqMul _ _ _ q332 q339) q352 :); have q363 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q57 q353 q362 :);
                                        have q375 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q19 rfl) q363 q374 :);
                                        have q420 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q375 q411 q419 :); have q431 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q420
                                        (Grains.Proof.pos (⟨1, 0, 0⟩) _ q18 rfl) q430 :); have q453 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q431 q447 q452 :);
                                        have q458 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q18 rfl) q453 q457 :);
                                        have q477 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q458 q476 (@RankCircuits.Cash.Proof.both ℝ _ q412 _ q147 q469 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q23 _ _
                                        (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q267 _ _ (@Eq.refl Bool true)) q77) :); (RankCircuits.Cash.Proof.hfalse q477 :)
                                      exact Classical.byContradiction q478))
    · refine ⟨?_,hf.small.fits.prod (Cabinet.small_key hk).fits⟩
      change (f.input.slots.prod (.single (.key f.k))).size ≤ _
      rw [SlotList.size_prod,SlotList.size_single]
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := SlotList.size (Bundle.slots (Catalog.Fork.input f))
       let q3 := P.s.M
       have q4 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
       have q5 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q4
       have q6 := Grains.Proof.lower _ _ _ q5 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
       have q7 := Grains.Proof.lower _ _ _ q6 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
       have q8 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
       have q9 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
       have q10 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q7 q8) (Grains.Proof.head _ _ _ _ q9)
       have q11 := Grains.Proof.pre_pos _ 1 _ q10 Grains.Proof.eps_pos
       let q12 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       have q13 := @RankCircuits.Cash.Proof.epsL ℝ q12 RankCircuits.Cash.Proof.eps
       let q14 : ℝ := Nat.cast q3
       have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 1 1 q13) rfl
       have q16 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q15
       have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 2 2 q13) rfl
       have q18 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q16 q17
       have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 4 1 q13) rfl
       have q20 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q18 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q14) q19
       have q21 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q12 q3 5) q20
       have q22 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q21 (@RankCircuits.Cash.Proof.normOne ℝ q12) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       have q23 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q24 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 (RankCircuits.Cash.Proof.pre q14 5 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q25 := @RankCircuits.Cash.Proof.azl ℝ q12 RankCircuits.Cash.Proof.z
       have q26 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q23 q24 q25
       have q27 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast (q3 ^ 5)) RankCircuits.Cash.Proof.eps) _ _ q22 q26
       have q28 := Eq.trans (@RankCircuits.Cash.Rules.castNatAdd ℝ q12 q2 1) (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNat ℝ _ 1)
         (@RankCircuits.Cash.Proof.ajs ℝ _ _ _))
       let q29 : ℝ := Nat.cast q2
       let q30 := RankCircuits.Cash.Proof.pre q29 1 RankCircuits.Cash.Proof.eps
       let q31 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q30
       have q32 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q23 (@RankCircuits.Cash.Proof.azl ℝ q12 q31)
       have q33 := @RankCircuits.Cash.Proof.aj ℝ q12 q31 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q14 5 RankCircuits.Cash.Proof.eps))
       have q34 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q28 q27 (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q32 q33)
       have q36 := @RankCircuits.Cash.Proof.sendCmp ℝ q12 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q2 q3 size
       have q37 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q38 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q30
       have q39 := @RankCircuits.Cash.Proof.normNeg ℝ _ q29 q31 q38 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q29) q37
       have q40 := @RankCircuits.Cash.Proof.ajs ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q14 1 RankCircuits.Cash.Proof.eps)) q38
       have q41 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q14) q39 q40
       have q43 := @RankCircuits.Cash.Proof.epsR ℝ q12 (RankCircuits.Cash.Proof.pre q14 1 RankCircuits.Cash.Proof.eps)
       have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 rfl
       have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 1 4 q13) rfl
       have q46 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q44 q45 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       have q48 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q7 q8) (Grains.Proof.head _ _ _ _ q9) 0 4 _ 4 _ _ (Grains.Proof.nil q14) rfl
       let q49 := RankCircuits.Cash.Proof.pre q14 4 RankCircuits.Cash.Proof.eps
       have q50 := Grains.Proof.step _ _ _ q7 q8 0 0 _ 256 RankCircuits.Cash.Proof.eps q49 q48 rfl
       have q51 := Grains.Proof.step _ _ _ q6 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 8192 RankCircuits.Cash.Proof.eps q49 q50 rfl
       have q52 := Grains.Proof.step _ _ _ q5 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 262144 RankCircuits.Cash.Proof.eps q49 q51 rfl
       have q53 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q4 0 0 _ 262144 RankCircuits.Cash.Proof.eps q49 q52 rfl
       let q54 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q49
       have q55 := Grains.Proof.repay 1000000 262144 13 RankCircuits.Cash.Proof.eps q49 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
         ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q54) (Grains.Proof.b_one 1000000 rfl) q53 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q56 := @RankCircuits.Cash.Proof.hpos ℝ q12 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
       have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨0, 1, 0⟩) q13 rfl
       have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q49) rfl
       have q59 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
         ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q49)
       have q60 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q57 q58 q59
       have q61 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q55 q56 q60
       have q62 := Grains.Proof.pre_pos _ 4 _ q10 Grains.Proof.eps_pos
       have q63 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q62 rfl
       have q64 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q54
       have q65 := @RankCircuits.Cash.Proof.aLeaf ℝ q12 q49 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
       have q66 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q61 q63 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q65 q64)
       have q68 := fun (q1 : ¬q2 + 1 ≤ q3 ^ 5) => have q35 := (RankCircuits.Cash.Proof.certify _ _ _ _ q34 (@RankCircuits.Cash.Proof.sendGap ℝ _ ℕ _ _ _ rfl (@RankCircuits.Cash.Proof.negLE ℕ _ _ _ q1)) :);
         have q42 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q35 (RankCircuits.Cash.Proof.certify _ _ _ _ q41 q36) (@RankCircuits.Cash.Proof.both ℝ _ q31 _ q38 _ _ _ _ q37 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
         (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); have q47 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.ge _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q11 rfl) q42 q46 :);
         have q67 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q47 q66 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q54 _ _ _ q23 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q49 _ _ rfl) q25) :);
         (RankCircuits.Cash.Proof.hfalse q67 :)
       exact Classical.byContradiction q68)
  · rw [e.minusI]
    · exact (i.image rfl).trans (by (set_option backward.isDefEq.respectTransparency false in
                                     let q2 := (s.mask.tag (Catalog.Fork.child f true)).rate
                                     let q3 := Shape.vol (Shape.prod (Shape.Code.shape f.K) (Shape.Code.shape f.I))
                                     let q4 : ℝ := Nat.cast P.s.G
                                     let q5 := q4 ^ 60
                                     let q6 : ℝ := Nat.cast (Scale.T P.s)
                                     let q7 := q6 ^ 400
                                     let q8 := Shape.vol (Catalog.Fork.shape f)
                                     have q9 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                     have q10 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q9
                                     have q11 := Grains.Proof.lower _ _ _ q10 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                     have q12 := Grains.Proof.lower _ _ _ q11 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                     have q13 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                     have q14 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                     have q15 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q12 q13) (Grains.Proof.head _ _ _ _ q14)
                                     have q16 := Grains.Proof.lower _ _ _ q15 (@Grains.Proof.head _ q6 1000000 _ (@Grains.Proof.tail q4 _ 64 _ q14))
                                     have q17 := Grains.Proof.pre_pos _ 400 _ q16 Grains.Proof.eps_pos
                                     have q18 := Grains.Proof.pre_pos _ 60 _ (Grains.Proof.lower _ _ _ q12 q13) Grains.Proof.eps_pos
                                     let q19 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                     have q20 := @RankCircuits.Cash.Proof.certify _ q19 RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q8 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q8)
                                       (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) v
                                     have q21 := Grains.Proof.step _ _ _ q15 (@Grains.Proof.head _ q6 1000000 _ (@Grains.Proof.tail q4 _ 64 _ q14)) 400 400 _ 0 _ _ (Grains.Proof.nil q6) rfl
                                     let q22 := RankCircuits.Cash.Proof.pre q6 400 RankCircuits.Cash.Proof.eps
                                     have q23 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q12 q13) (Grains.Proof.head _ _ _ _ q14) 1 1 _ 0 q22 q22 q21 rfl
                                     let q24 : ℝ := Nat.cast P.s.M
                                     let q25 := RankCircuits.Cash.Proof.pre q24 1 q22
                                     have q26 := Grains.Proof.step _ _ _ q12 q13 0 59 _ 59 q25 q25 q23 rfl
                                     let q27 := RankCircuits.Cash.Proof.pre q4 59 q25
                                     have q28 := Grains.Proof.step _ _ _ q11 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 1888 q25 q27 q26 rfl
                                     have q29 := Grains.Proof.step _ _ _ q10 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 60416 q25 q27 q28 rfl
                                     have q30 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q9 0 0 _ 60416 q25 q27 q29 rfl
                                     let q31 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q27
                                     have q32 := Grains.Proof.repay 1000000 60416 13 q25 q27 (RankCircuits.Cash.Proof.node q31 (RankCircuits.Cash.Proof.leaf
                                       ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q25)) (Grains.Proof.b_one 1000000 rfl) q30 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                     have q33 := @RankCircuits.Cash.Proof.hpos ℝ q19 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                     have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q19 q27) rfl
                                     have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q19 q25) rfl
                                     let q36 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q25
                                     have q37 := @RankCircuits.Cash.Proof.aj ℝ q19 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q27) q36
                                     have q38 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q34 q35 q37
                                     have q39 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q32 q33 q38
                                     have q40 := Grains.Proof.pre_pos _ 59 _ (Grains.Proof.lower _ _ _ q12 q13) (Grains.Proof.pre_pos _ 1 _ q15 q17)
                                     have q41 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q40 rfl
                                     have q42 := @RankCircuits.Cash.Proof.aLeaf ℝ q19 q27 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                       (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                     have q43 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q42 (@RankCircuits.Cash.Proof.aj ℝ q19 q31 q36)
                                     have q44 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q39 q41 q43
                                     let q45 := RankCircuits.Cash.Proof.pre q8 1 RankCircuits.Cash.Proof.eps
                                     have q46 := RankCircuits.Cash.Proof.preR q6 _ _ _ 400 (@RankCircuits.Cash.Proof.epsR ℝ q19 q45)
                                     have q47 := RankCircuits.Cash.Proof.preR q4 _ _ _ 59 (RankCircuits.Cash.Proof.preR q24 _ _ _ 1 q46)
                                     have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q47 rfl
                                     have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q24 _ _ _ 1 q46) rfl
                                     let q50 := RankCircuits.Cash.Proof.pre q6 400 q45
                                     let q51 := RankCircuits.Cash.Proof.pre q24 1 q50
                                     let q52 := RankCircuits.Cash.Proof.pre q4 59 q51
                                     let q53 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q52
                                     let q54 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q51
                                     have q55 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q48 q49 (@RankCircuits.Cash.Proof.aj ℝ q19 q53 q54)
                                     have q56 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q20 q44 q55
                                     have q57 := Grains.Proof.pre_pos _ 1 _ (Grains.Proof.lower _ _ _ q12 q13) Grains.Proof.eps_pos
                                     let q58 := RankCircuits.Cash.Proof.pre q5⁻¹ 1 RankCircuits.Cash.Proof.eps
                                     have q59 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q19 q58)
                                     have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q59 (@Eq.refl Bool true)
                                     have q61 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q19 q3) (@RankCircuits.Cash.Proof.normAtom ℝ q19 (q5⁻¹)) q60
                                     have q62 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q19 q3 q5) q61
                                     have q63 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q19 q2) q62 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                     let q64 := RankCircuits.Cash.Proof.pre q7⁻¹ 1 RankCircuits.Cash.Proof.eps
                                     have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q19 q64) (@Eq.refl Bool true)
                                     have q66 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q19) (@RankCircuits.Cash.Proof.normAtom ℝ q19 (q7⁻¹)) q65
                                     have q67 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q19 1 q7) q66
                                     have q68 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q63 q67 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q69 := @RankCircuits.Cash.Proof.normAtom ℝ q19 (Db.rkey p (Catalog.Fork.i f))
                                     let q70 := RankCircuits.Cash.Proof.pre q4⁻¹ 1 RankCircuits.Cash.Proof.eps
                                     have q71 := RankCircuits.Cash.Proof.preL q8 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q19 q70)
                                     have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q71 rfl
                                     have q73 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q19 q8) (@RankCircuits.Cash.Proof.normAtom ℝ q19 (q4⁻¹)) q72
                                     have q74 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q19 q8 q4) q73
                                     have q75 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q19 (q24⁻¹)) q74 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q76 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q69 q75 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     let q77 := RankCircuits.Cash.Proof.pre (Db.rkey p (Catalog.Fork.i f)) 1 RankCircuits.Cash.Proof.eps
                                     have q78 := @RankCircuits.Cash.Proof.cLeaf ℝ q19 q77 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q79 := @RankCircuits.Cash.Proof.azl ℝ q19 RankCircuits.Cash.Proof.z
                                     let q80 := RankCircuits.Cash.Proof.pre q24⁻¹ 1 RankCircuits.Cash.Proof.eps
                                     have q81 := @RankCircuits.Cash.Proof.cLeaf ℝ q19 q80 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     let q82 := RankCircuits.Cash.Proof.pre q8 1 q70
                                     have q83 := @RankCircuits.Cash.Proof.cLeaf ℝ q19 q82 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q84 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q81 q83 q79
                                     have q85 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q78 q84 q79
                                     have q86 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q68 (RankCircuits.Cash.Proof.normNeg _ _ _ q76 q85) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                                       (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                     have q88 := RankCircuits.Cash.Proof.preR q6 _ _ _ 400 (@RankCircuits.Cash.Proof.epsR ℝ q19 q77)
                                     have q89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q88 rfl
                                     let q90 := RankCircuits.Cash.Proof.pre q3 1 q58
                                     have q91 := RankCircuits.Cash.Proof.preR q6 _ _ _ 400 (@RankCircuits.Cash.Proof.epsR ℝ q19 q90)
                                     have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q91 (@Eq.refl Bool true)
                                     let q93 := RankCircuits.Cash.Proof.pre q6 400 q77
                                     let q94 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q93
                                     let q95 := RankCircuits.Cash.Proof.pre q6 400 q90
                                     let q96 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q95
                                     have q97 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q89 q92 (@RankCircuits.Cash.Proof.aj ℝ q19 q94 q96)
                                     let q98 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                                     have q99 := RankCircuits.Cash.Proof.preR q6 _ _ _ 400 (@RankCircuits.Cash.Proof.epsR ℝ q19 q98)
                                     have q100 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q99 (@Eq.refl Bool true)
                                     let q101 := RankCircuits.Cash.Proof.pre q6 400 q98
                                     have q102 := @RankCircuits.Cash.Proof.aj ℝ q19 (RankCircuits.Cash.Proof.node q94 q96) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q101)
                                     have q103 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q97 q100 q102
                                     have q104 := RankCircuits.Cash.Proof.preR q6 _ _ _ 400 (@RankCircuits.Cash.Proof.epsR ℝ q19 q80)
                                     have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q104 rfl
                                     have q106 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q82 RankCircuits.Cash.Proof.eps q82 400 (@RankCircuits.Cash.Proof.epsR ℝ q19 q82)
                                     have q107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q106 (@Eq.refl Bool true)
                                     let q108 := RankCircuits.Cash.Proof.pre q6 400 q80
                                     let q109 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q108
                                     let q110 := RankCircuits.Cash.Proof.pre q6 400 q82
                                     let q111 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q110
                                     have q112 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q105 q107 (@RankCircuits.Cash.Proof.aj ℝ q19 q109 q111)
                                     have q113 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q64 RankCircuits.Cash.Proof.eps q64 400 (@RankCircuits.Cash.Proof.epsR ℝ q19 q64)
                                     have q114 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q113 (@Eq.refl Bool true)
                                     let q115 := RankCircuits.Cash.Proof.pre q6 400 q64
                                     let q116 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q115
                                     have q117 := @RankCircuits.Cash.Proof.aj ℝ q19 (RankCircuits.Cash.Proof.node q109 q111) q116
                                     have q118 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q112 q114 q117
                                     have q119 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q103 q118 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q121 := @RankCircuits.Cash.Proof.epsL ℝ q19 RankCircuits.Cash.Proof.eps
                                     have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 1 1 q121) rfl
                                     have q123 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q6 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q6)) q122
                                     have q124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 2 1 q121) rfl
                                     have q125 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q123 (@RankCircuits.Cash.Proof.normAtom ℝ q19 q6) q124
                                     have q126 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 3 3 q121) rfl
                                     have q127 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q125 q126
                                     have q128 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 6 6 q121) rfl
                                     have q129 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q127 q128
                                     have q130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 12 12 q121) rfl
                                     have q131 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q129 q130
                                     have q132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 24 1 q121) rfl
                                     have q133 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q131 (@RankCircuits.Cash.Proof.normAtom ℝ q19 q6) q132
                                     have q134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 25 25 q121) rfl
                                     have q135 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q133 q134
                                     have q136 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 50 50 q121) rfl
                                     have q137 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q135 q136
                                     have q138 := RankCircuits.Cash.Proof.preB q6 _ _ _ 100 100 q121
                                     have q139 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q138 rfl
                                     have q140 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q137 q139
                                     have q141 := RankCircuits.Cash.Proof.preB q6 _ _ _ 200 200 q121
                                     have q142 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q141 rfl
                                     have q143 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q140 q142
                                     have q144 := RankCircuits.Cash.Proof.preL q6 _ _ _ 400 (@RankCircuits.Cash.Proof.epsL ℝ q19 q64)
                                     have q145 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q144 rfl
                                     have q146 := @RankCircuits.Cash.Proof.ajs ℝ q19 q116 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                     have q147 := Grains.Proof.invert q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q22) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q64) q116 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                       ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q116) q143 (@RankCircuits.Cash.Proof.normAtom ℝ q19 (q7⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q17 rfl) q145 q146
                                     have q148 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q121 rfl
                                     have q149 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q19 q115) (@Eq.refl Bool true)
                                     have q150 := @RankCircuits.Cash.Proof.aj ℝ q19 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q115)
                                     have q151 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q148 q149 q150
                                     have q153 := @RankCircuits.Cash.Proof.epsL ℝ q19 (RankCircuits.Cash.Proof.pre q4 60 RankCircuits.Cash.Proof.eps)
                                     have q154 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q153 rfl
                                     have q155 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q93 RankCircuits.Cash.Proof.eps q93 60 (@RankCircuits.Cash.Proof.epsR ℝ q19 q93)
                                     have q156 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q155 (@Eq.refl Bool true)
                                     have q157 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q95 RankCircuits.Cash.Proof.eps q95 60 (@RankCircuits.Cash.Proof.epsR ℝ q19 q95)
                                     have q158 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q157 (@Eq.refl Bool true)
                                     let q159 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 60 q93)
                                     let q160 := RankCircuits.Cash.Proof.pre q4 60 q95
                                     let q161 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q160
                                     have q162 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q156 q158 (@RankCircuits.Cash.Proof.aj ℝ q19 q159 q161)
                                     have q163 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q101 RankCircuits.Cash.Proof.eps q101 60 (@RankCircuits.Cash.Proof.epsR ℝ q19 q101)
                                     have q164 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q163 (@Eq.refl Bool true)
                                     let q165 := RankCircuits.Cash.Proof.node q159 q161
                                     let q166 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 60 q101)
                                     have q167 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q162 q164 (@RankCircuits.Cash.Proof.ajs ℝ q19 q165 q166)
                                     have q168 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q154 q167 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q169 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q108 RankCircuits.Cash.Proof.eps q108 60 (@RankCircuits.Cash.Proof.epsR ℝ q19 q108)
                                     have q170 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q169 (@Eq.refl Bool true)
                                     have q171 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q110 RankCircuits.Cash.Proof.eps q110 60 (@RankCircuits.Cash.Proof.epsR ℝ q19 q110)
                                     have q172 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q171 (@Eq.refl Bool true)
                                     let q173 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 60 q108)
                                     let q174 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 60 q110)
                                     have q175 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q170 q172 (@RankCircuits.Cash.Proof.ajs ℝ q19 q173 q174)
                                     have q176 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q168 q175 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q178 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 2 1 q121) rfl
                                     have q179 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 1 1 q121) rfl
                                     have q180 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q4 _ (@RankCircuits.Cash.Proof.normAtom ℝ q19 q4)) q179
                                     have q181 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q180 (@RankCircuits.Cash.Proof.normAtom ℝ q19 q4) q178
                                     have q182 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 3 3 q121) rfl
                                     have q183 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q181 q182
                                     have q184 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 6 1 q121) rfl
                                     have q185 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q183 (@RankCircuits.Cash.Proof.normAtom ℝ q19 q4) q184
                                     have q186 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 7 7 q121) rfl
                                     have q187 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q185 q186
                                     have q188 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 14 1 q121) rfl
                                     have q189 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q187 (@RankCircuits.Cash.Proof.normAtom ℝ q19 q4) q188
                                     have q190 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 15 15 q121) rfl
                                     have q191 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q189 q190
                                     have q192 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 30 30 q121) rfl
                                     have q193 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q191 q192
                                     have q194 := RankCircuits.Cash.Proof.preL q4 _ _ _ 60 (@RankCircuits.Cash.Proof.epsL ℝ q19 q58)
                                     have q195 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q194 rfl
                                     have q196 := @RankCircuits.Cash.Proof.ajs ℝ q19 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 60 q58)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                     have q197 := Grains.Proof.invert _ _ _ _ _ q193 (@RankCircuits.Cash.Proof.normAtom ℝ q19 (q5⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q18 rfl) q195 q196
                                     have q198 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q58 RankCircuits.Cash.Proof.eps q58 1 (@RankCircuits.Cash.Proof.epsR ℝ q19 q58)
                                     let q199 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
                                     have q200 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q58 q199 q90 400 q198
                                     have q201 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q4 _ _ _ 60 q200) rfl
                                     let q202 := RankCircuits.Cash.Proof.pre q6 400 q199
                                     have q203 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q19 q202) (@Eq.refl Bool true)
                                     let q204 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q202
                                     let q205 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q160
                                     have q206 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q203 q201 (@RankCircuits.Cash.Proof.aj ℝ q19 q204 q205)
                                     let q207 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 60 RankCircuits.Cash.Proof.eps)
                                     have q208 := @RankCircuits.Cash.Proof.cLeaf ℝ q19 q160 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q209 := @RankCircuits.Cash.Proof.left1 ℝ _ q159 q161 q205 RankCircuits.Cash.Proof.z q159 q208 (@RankCircuits.Cash.Proof.azr ℝ q19 q159)
                                     let q210 := RankCircuits.Cash.Proof.node q166 q159
                                     have q211 := @RankCircuits.Cash.Proof.left1 ℝ _ q166 q165 q205 q159 q210 q209 (@RankCircuits.Cash.Proof.aj ℝ q19 q166 q159)
                                     let q212 := RankCircuits.Cash.Proof.node q204 q207
                                     have q213 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q19 q207 q204) q211 (@RankCircuits.Cash.Proof.aj ℝ q19 q212 q210)
                                     have q214 := @RankCircuits.Cash.Proof.aj ℝ q19 (RankCircuits.Cash.Proof.node q212 q210) (RankCircuits.Cash.Proof.node q174 q173)
                                     have q215 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q213 q214
                                     have q217 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 60 1 q121) rfl
                                     have q218 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q202 RankCircuits.Cash.Proof.eps q202 1 (@RankCircuits.Cash.Proof.epsR ℝ q19 q202)
                                     have q219 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q218 (@Eq.refl Bool true)
                                     let q220 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 1 q202)
                                     let q221 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 61 RankCircuits.Cash.Proof.eps)
                                     have q222 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q219 q217 (@RankCircuits.Cash.Proof.ajs ℝ q19 q220 q221)
                                     have q223 := RankCircuits.Cash.Proof.preB q4 _ _ _ 60 1 (@RankCircuits.Cash.Proof.epsR ℝ q19 q101)
                                     have q224 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q223 rfl
                                     have q225 := RankCircuits.Cash.Proof.preB q4 _ _ _ 60 1 (@RankCircuits.Cash.Proof.epsR ℝ q19 q93)
                                     have q226 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q225 rfl
                                     let q227 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 61 q101)
                                     let q228 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 61 q93)
                                     have q229 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q224 q226 (@RankCircuits.Cash.Proof.aj ℝ q19 q227 q228)
                                     let q230 := RankCircuits.Cash.Proof.node q221 q220
                                     let q231 := RankCircuits.Cash.Proof.node q227 q228
                                     have q232 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q222 q229 (@RankCircuits.Cash.Proof.ajs ℝ q19 q230 q231)
                                     have q233 := RankCircuits.Cash.Proof.preB q4 _ _ _ 60 1 (@RankCircuits.Cash.Proof.epsR ℝ q19 q110)
                                     have q234 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q233 rfl
                                     have q235 := RankCircuits.Cash.Proof.preB q4 _ _ _ 60 1 (@RankCircuits.Cash.Proof.epsR ℝ q19 q108)
                                     have q236 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q235 rfl
                                     let q237 := RankCircuits.Cash.Proof.pre q4 61 q110
                                     let q238 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q237
                                     let q239 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 61 q108)
                                     have q240 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q234 q236 (@RankCircuits.Cash.Proof.aj ℝ q19 q238 q239)
                                     let q241 := RankCircuits.Cash.Proof.node q231 q230
                                     let q242 := RankCircuits.Cash.Proof.node q238 q239
                                     have q243 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q232 q240 (@RankCircuits.Cash.Proof.ajs ℝ q19 q241 q242)
                                     have q245 := RankCircuits.Cash.Proof.preR q8 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q19 q70)
                                     have q246 := @RankCircuits.Cash.Proof.preB ℝ _ q4 q70 q50 q110 1 60 (RankCircuits.Cash.Proof.preR q6 _ _ _ 400 q245)
                                     have q247 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q246 rfl
                                     let q248 := RankCircuits.Cash.Proof.pre q4 60 q50
                                     have q249 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q19 q248) (@Eq.refl Bool true)
                                     let q250 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q248
                                     let q251 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q237
                                     have q252 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q249 q247 (@RankCircuits.Cash.Proof.ajs ℝ q19 q250 q251)
                                     have q253 := RankCircuits.Cash.Proof.preL q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q19 q70)
                                     have q254 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q253 rfl
                                     have q255 := @RankCircuits.Cash.Proof.ajs ℝ q19 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 1 q70)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                     have q256 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q19 q4) (@RankCircuits.Cash.Proof.normAtom ℝ q19 (q4⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q57 rfl) q254 q255
                                     have q257 := @RankCircuits.Cash.Proof.cLeaf ℝ q19 q237 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q258 := @RankCircuits.Cash.Proof.left0 ℝ _ q238 q239 q251 RankCircuits.Cash.Proof.z q239 q257 (@RankCircuits.Cash.Proof.azl ℝ q19 q239)
                                     let q259 := RankCircuits.Cash.Proof.node q239 q250
                                     have q260 := @RankCircuits.Cash.Proof.right0 ℝ _ q251 q250 q242 q239 q259 q258 (@RankCircuits.Cash.Proof.aj ℝ q19 q239 q250)
                                     have q261 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q260 (@RankCircuits.Cash.Proof.aj ℝ q19 q259 q241)
                                     have q263 := Grains.Proof.pre_pos _ 1 _ q15 Grains.Proof.eps_pos
                                     have q264 := @RankCircuits.Cash.Proof.preR ℝ _ q24 q50 RankCircuits.Cash.Proof.eps q50 1 (@RankCircuits.Cash.Proof.epsR ℝ q19 q50)
                                     let q265 := RankCircuits.Cash.Proof.pre q24 1 RankCircuits.Cash.Proof.eps
                                     have q266 := @RankCircuits.Cash.Proof.preL ℝ _ q4 q50 q265 q51 60 q264
                                     have q267 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q266 (@Eq.refl Bool true)
                                     have q268 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q4 q108 q265 _ 61 (@RankCircuits.Cash.Proof.preR ℝ _ q24 q108 _ q108 1
                                       (@RankCircuits.Cash.Proof.epsR ℝ q19 q108))) rfl
                                     let q269 := RankCircuits.Cash.Proof.pre q4 61 (RankCircuits.Cash.Proof.pre q24 1 q108)
                                     let q270 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q269
                                     let q271 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 60 q51)
                                     have q272 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q268 q267 (@RankCircuits.Cash.Proof.ajs ℝ q19 q270 q271)
                                     have q273 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q4 q101 q265 _ 61 (@RankCircuits.Cash.Proof.preR ℝ _ q24 q101 _ q101 1
                                       (@RankCircuits.Cash.Proof.epsR ℝ q19 q101))) rfl
                                     have q274 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q4 q93 q265 _ 61 (@RankCircuits.Cash.Proof.preR ℝ _ q24 q93 _ q93 1
                                       (@RankCircuits.Cash.Proof.epsR ℝ q19 q93))) rfl
                                     let q275 := RankCircuits.Cash.Proof.pre q24 1 q101
                                     let q276 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 61 q275)
                                     let q277 := RankCircuits.Cash.Proof.pre q24 1 q93
                                     let q278 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 61 q277)
                                     have q279 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q273 q274 (@RankCircuits.Cash.Proof.aj ℝ q19 q276 q278)
                                     have q280 := RankCircuits.Cash.Proof.preL q4 _ _ _ 61 (@RankCircuits.Cash.Proof.epsL ℝ q19 q265)
                                     have q281 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q280 rfl
                                     have q282 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q4 q202 q265 _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q24 q202 _ q202 1
                                       (@RankCircuits.Cash.Proof.epsR ℝ q19 q202))) rfl
                                     let q283 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 61 q265)
                                     let q284 := RankCircuits.Cash.Proof.pre q24 1 q202
                                     let q285 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 1 q284)
                                     have q286 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q281 q282 (@RankCircuits.Cash.Proof.ajs ℝ q19 q283 q285)
                                     have q287 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q279 q286 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q288 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q272 q287 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                     have q290 := RankCircuits.Cash.Proof.preL q24 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q19 q80)
                                     have q291 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q290 rfl
                                     have q292 := @RankCircuits.Cash.Proof.ajs ℝ q19 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q24 1 q80)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                     have q293 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q19 q24) (@RankCircuits.Cash.Proof.normAtom ℝ q19 (q24⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q263 rfl) q291 q292
                                     let q294 := RankCircuits.Cash.Proof.pre q4 61 q22
                                     have q295 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q19 q294) (@Eq.refl Bool true)
                                     have q296 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q4 _ q22 _ 61 (@RankCircuits.Cash.Proof.preL ℝ _ q24 q80 q22 q108 1 q104)) rfl
                                     let q297 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q294
                                     let q298 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q269
                                     have q299 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q295 q296 (@RankCircuits.Cash.Proof.ajs ℝ q19 q297 q298)
                                     have q300 := @RankCircuits.Cash.Proof.cLeaf ℝ q19 q269 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q301 := @RankCircuits.Cash.Proof.right0 ℝ _ q298 q297 q270 RankCircuits.Cash.Proof.z q297 q300 (@RankCircuits.Cash.Proof.azl ℝ q19 q297)
                                     let q302 := RankCircuits.Cash.Proof.node q271 q297
                                     have q303 := @RankCircuits.Cash.Proof.left1 ℝ _ q271 q270 (RankCircuits.Cash.Proof.node q298 q297) q297 q302 q301 (@RankCircuits.Cash.Proof.aj ℝ q19 q271 q297)
                                     have q304 := @RankCircuits.Cash.Proof.aj ℝ q19 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q276 q278) (RankCircuits.Cash.Proof.node q285 q283)) q302
                                     have q305 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q303 q304
                                     have q307 := RankCircuits.Cash.Proof.preB q4 _ _ _ 1 60 (@RankCircuits.Cash.Proof.epsL ℝ q19 q22)
                                     have q308 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q307 rfl
                                     have q309 := @RankCircuits.Cash.Proof.preB ℝ _ q4 RankCircuits.Cash.Proof.eps q51 q51 1 59 (@RankCircuits.Cash.Proof.epsL ℝ q19 q51)
                                     have q310 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q309 (@Eq.refl Bool true)
                                     have q311 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q308 q310 (@RankCircuits.Cash.Proof.ajs ℝ q19 q297 q271)
                                     have q312 := @RankCircuits.Cash.Proof.preB ℝ _ q4 RankCircuits.Cash.Proof.eps q275 q275 1 60 (@RankCircuits.Cash.Proof.epsL ℝ q19 q275)
                                     have q313 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q312 (@Eq.refl Bool true)
                                     have q314 := @RankCircuits.Cash.Proof.preB ℝ _ q4 RankCircuits.Cash.Proof.eps q277 q277 1 60 (@RankCircuits.Cash.Proof.epsL ℝ q19 q277)
                                     have q315 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q314 (@Eq.refl Bool true)
                                     have q316 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q313 q315 (@RankCircuits.Cash.Proof.aj ℝ q19 q276 q278)
                                     have q317 := RankCircuits.Cash.Proof.preB q4 _ _ _ 1 60 (@RankCircuits.Cash.Proof.epsL ℝ q19 q265)
                                     have q318 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q317 rfl
                                     have q319 := @RankCircuits.Cash.Proof.preL ℝ _ q4 RankCircuits.Cash.Proof.eps q284 q284 1 (@RankCircuits.Cash.Proof.epsL ℝ q19 q284)
                                     have q320 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q319 (@Eq.refl Bool true)
                                     have q321 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q318 q320 (@RankCircuits.Cash.Proof.ajs ℝ q19 q283 q285)
                                     have q322 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q316 q321 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q323 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q311 q322 (@RankCircuits.Cash.Proof.ajs ℝ _ q302 _)
                                     have q325 := @RankCircuits.Cash.Proof.cLeaf ℝ q19 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q326 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q19 q8) q325
                                     have q327 := @RankCircuits.Cash.Proof.aj ℝ q19 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q199) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q45)
                                     have q328 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q19 q3) q326 q327
                                     have q329 := @Shape.vol_eq_of_iso P.g (SlotList.bundle (Catalog.tokens P.C) (SlotList.ofFamily f.arg)) (Shape.prod (Shape.Code.shape f.K) (Shape.Code.shape f.I)) f.e
                                     have q330 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q328 q329
                                     have q331 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q199 RankCircuits.Cash.Proof.eps q199 400 (@RankCircuits.Cash.Proof.epsR ℝ q19 q199)
                                     have q332 := @RankCircuits.Cash.Proof.preR ℝ _ q24 q199 q22 q202 1 q331
                                     have q333 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q332 (@Eq.refl Bool true)
                                     have q334 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q24 _ _ _ 1 q46) rfl
                                     let q335 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q51
                                     have q336 := @RankCircuits.Cash.Proof.ajs ℝ q19 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q284) q335
                                     have q337 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q333 q334 q336
                                     let q338 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 60 q277)
                                     let q339 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 60 q275)
                                     let q340 := RankCircuits.Cash.Proof.node q335 q338
                                     have q341 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q19 q338 q335) (@RankCircuits.Cash.Proof.aj ℝ q19 q339 q340)
                                     have q342 := @RankCircuits.Cash.Proof.cLeaf ℝ q19 q284 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     let q343 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 60 q265)
                                     have q344 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q342 (@RankCircuits.Cash.Proof.azr ℝ q19 q343)
                                     let q345 := RankCircuits.Cash.Proof.node q339 q340
                                     have q346 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q341 q344 (@RankCircuits.Cash.Proof.aj ℝ q19 q345 q343)
                                     let q347 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 60 q22)
                                     let q348 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q52
                                     have q349 := @RankCircuits.Cash.Proof.aj ℝ q19 (RankCircuits.Cash.Proof.node q347 q348) (RankCircuits.Cash.Proof.node q345 q343)
                                     have q350 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q346 q349
                                     have q352 := @RankCircuits.Cash.Proof.cLeaf ℝ q19 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q353 := @RankCircuits.Cash.Proof.right1 ℝ _ q347 q348 q53 RankCircuits.Cash.Proof.z q347 q352 (@RankCircuits.Cash.Proof.azr ℝ q19 q347)
                                     have q354 := @RankCircuits.Cash.Proof.cLeaf ℝ q19 q51 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q355 := @RankCircuits.Cash.Proof.right0 ℝ _ q335 q338 q54 RankCircuits.Cash.Proof.z q338 q354 (@RankCircuits.Cash.Proof.azl ℝ q19 q338)
                                     let q356 := RankCircuits.Cash.Proof.node q339 q338
                                     have q357 := @RankCircuits.Cash.Proof.right1 ℝ _ q339 q340 q54 q338 q356 q355 (@RankCircuits.Cash.Proof.aj ℝ q19 q339 q338)
                                     have q358 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q357 (@RankCircuits.Cash.Proof.aj ℝ q19 q356 q343)
                                     have q359 := @RankCircuits.Cash.Proof.aj ℝ q19 q347 (RankCircuits.Cash.Proof.node q356 q343)
                                     have q360 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q353 q358 q359
                                     have q362 := RankCircuits.Cash.Proof.preL q4 _ _ _ 60 (@RankCircuits.Cash.Proof.epsL ℝ q19 q277)
                                     have q363 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q362 rfl
                                     have q364 := RankCircuits.Cash.Proof.preL q4 _ _ _ 60 (@RankCircuits.Cash.Proof.epsL ℝ q19 q275)
                                     have q365 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q364 rfl
                                     have q366 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q363 q365 (@RankCircuits.Cash.Proof.ajs ℝ q19 q338 q339)
                                     have q367 := RankCircuits.Cash.Proof.preL q4 _ _ _ 60 (@RankCircuits.Cash.Proof.epsL ℝ q19 q265)
                                     have q368 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q367 rfl
                                     have q369 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q366 q368 (@RankCircuits.Cash.Proof.aj ℝ q19 q356 q343)
                                     have q370 := RankCircuits.Cash.Proof.preL q4 _ _ _ 60 (@RankCircuits.Cash.Proof.epsL ℝ q19 q22)
                                     have q371 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q370 rfl
                                     have q372 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q371 q369 q359
                                     have q374 := @RankCircuits.Cash.Proof.cLeaf ℝ q19 q98 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     let q375 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q98
                                     let q376 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q98
                                     have q377 := @RankCircuits.Cash.Proof.normNeg ℝ _ q2 q375 q376 (@RankCircuits.Cash.Proof.normAtom ℝ q19 q2) q374
                                     let q378 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q77
                                     have q379 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q69 q377 (@RankCircuits.Cash.Proof.aj ℝ q19 q378 q376)
                                     have q380 := @RankCircuits.Cash.Proof.cLeaf ℝ q19 q98 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q381 := @RankCircuits.Cash.Proof.both ℝ _ q378 q376 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q77) q375 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q78 q380 q79
                                     have q382 := @RankCircuits.Cash.Proof.cLeaf ℝ q19 q77 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q383 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q382 q374 q79
                                     have q384 := RankCircuits.Cash.Proof.normNeg _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q379 q381) q383
                                     let q385 := Db.rkey p (Catalog.Fork.i f) - (s.mask.tag (Catalog.Fork.i f)).rate
                                     let q386 := |q385|
                                     let q387 := RankCircuits.Cash.Proof.pre q386 1 RankCircuits.Cash.Proof.eps
                                     let q388 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q387
                                     have q389 := @RankCircuits.Cash.Proof.ajs ℝ q19 q388 (RankCircuits.Cash.Proof.node q378 q376)
                                     have q390 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q19 q386) q384 q389
                                     let q391 := |q385|
                                     let q392 := -q385
                                     have q393 := @And.right (0 ≤ q391) (q385 ≤ q391 ∧ q392 ≤ q391 ∧ (q391 = q385 ∨ q391 = q392)) (@RankCircuits.Cash.Rules.abs_rule ℝ q19 q385)
                                     have q394 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q390 (And.left (And.right q393))
                                     have q395 := Grains.Proof.pos (⟨1, 0, 0⟩) _ (Grains.Proof.pre_pos _ 1 _ q15 q17) rfl
                                     have q396 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q387 RankCircuits.Cash.Proof.eps q387 400 (@RankCircuits.Cash.Proof.epsR ℝ q19 q387)
                                     let q397 := RankCircuits.Cash.Proof.pre q6 400 q387
                                     have q398 := @RankCircuits.Cash.Proof.preR ℝ _ q24 q387 q22 q397 1 q396
                                     have q399 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q398 (@Eq.refl Bool true)
                                     have q400 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q24 _ _ _ 1 q88) rfl
                                     have q401 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q24 _ _ _ 1 q99) rfl
                                     let q402 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q277
                                     let q403 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q275
                                     have q404 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q400 q401 (@RankCircuits.Cash.Proof.aj ℝ q19 q402 q403)
                                     let q405 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q24 1 q397)
                                     have q406 := @RankCircuits.Cash.Proof.ajs ℝ q19 (RankCircuits.Cash.Proof.node q402 q403) q405
                                     have q407 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q404 q399 q406
                                     have q408 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q394 q395 q407
                                     let q409 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q22
                                     have q410 := @RankCircuits.Cash.Proof.cLeaf ℝ q19 q277 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q411 := @RankCircuits.Cash.Proof.cLeaf ℝ q19 q275 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q412 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q277) (RankCircuits.Cash.Proof.leaf
                                       ⟨1, 0, 0⟩ q275) q402 q403 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q410 q411 q79
                                     let q413 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q265
                                     have q414 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q412 (@RankCircuits.Cash.Proof.azl ℝ q19 q413)
                                     have q415 := @RankCircuits.Cash.Proof.aj ℝ q19 (RankCircuits.Cash.Proof.node q409 q405) q413
                                     have q416 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q19 q409 q405) q414 q415
                                     have q418 := Grains.Proof.pre_pos _ 500 _ q16 Grains.Proof.eps_pos
                                     have q419 := RankCircuits.Cash.Proof.preB q6 _ _ _ 400 500 q121
                                     have q420 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q419 rfl
                                     have q421 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q24 q397 _ _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q6 q387 _ q387 400 500
                                       (@RankCircuits.Cash.Proof.epsR ℝ q19 q387))) rfl
                                     let q422 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q6 900 RankCircuits.Cash.Proof.eps)
                                     let q423 := RankCircuits.Cash.Proof.pre q24 1 (RankCircuits.Cash.Proof.pre q6 900 q387)
                                     let q424 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q423
                                     have q425 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q420 q421 (@RankCircuits.Cash.Proof.aj ℝ q19 q422 q424)
                                     let q426 := RankCircuits.Cash.Proof.pre q6 500 RankCircuits.Cash.Proof.eps
                                     have q427 := RankCircuits.Cash.Proof.preL q24 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q19 q426)
                                     have q428 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q427 rfl
                                     let q429 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q24 1 q426)
                                     have q430 := @RankCircuits.Cash.Proof.aj ℝ q19 (RankCircuits.Cash.Proof.node q422 q424) q429
                                     have q431 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q425 q428 q430
                                     let q433 := q6 ^ 500
                                     let q434 := RankCircuits.Cash.Proof.pre q433⁻¹ 1 RankCircuits.Cash.Proof.eps
                                     have q435 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q19 q434) (@Eq.refl Bool true)
                                     have q436 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q19) (@RankCircuits.Cash.Proof.normAtom ℝ q19 (q433⁻¹)) q435
                                     have q437 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q19 1 q433) q436
                                     have q438 := @RankCircuits.Cash.Proof.cLeaf ℝ q19 q387 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     let q439 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q387
                                     have q440 := @RankCircuits.Cash.Proof.normNeg ℝ _ q386 q388 q439 (@RankCircuits.Cash.Proof.normAtom ℝ q19 q386) q438
                                     let q441 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q434
                                     have q442 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q437 q440 (@RankCircuits.Cash.Proof.aj ℝ q19 q441 q439)
                                     have q443 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q442 ei
                                     have q444 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q434 RankCircuits.Cash.Proof.eps q434 500 (@RankCircuits.Cash.Proof.epsR ℝ q19 q434)
                                     have q445 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q444 (@Eq.refl Bool true)
                                     have q446 := RankCircuits.Cash.Proof.preR q6 _ _ _ 500 (@RankCircuits.Cash.Proof.epsR ℝ q19 q387)
                                     have q447 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q446 rfl
                                     let q448 := RankCircuits.Cash.Proof.pre q6 500 q434
                                     let q449 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q448
                                     have q450 := @RankCircuits.Cash.Proof.aj ℝ q19 q449 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q6 500 q387))
                                     have q451 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q445 q447 q450
                                     have q452 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q443 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q418 rfl) q451
                                     have q453 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 7 7 q121) rfl
                                     have q454 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 6 1 q121) rfl
                                     have q455 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q127 (@RankCircuits.Cash.Proof.normAtom ℝ q19 q6) q454
                                     have q456 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q455 q453
                                     have q457 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 14 1 q121) rfl
                                     have q458 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q456 (@RankCircuits.Cash.Proof.normAtom ℝ q19 q6) q457
                                     have q459 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 15 15 q121) rfl
                                     have q460 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q458 q459
                                     have q461 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 30 1 q121) rfl
                                     have q462 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q460 (@RankCircuits.Cash.Proof.normAtom ℝ q19 q6) q461
                                     have q463 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 31 31 q121) rfl
                                     have q464 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q462 q463
                                     have q465 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 62 62 q121) rfl
                                     have q466 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q464 q465
                                     have q467 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 124 1 q121) rfl
                                     have q468 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q466 (@RankCircuits.Cash.Proof.normAtom ℝ q19 q6) q467
                                     have q469 := RankCircuits.Cash.Proof.preB q6 _ _ _ 125 125 q121
                                     have q470 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q469 rfl
                                     have q471 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q468 q470
                                     have q472 := RankCircuits.Cash.Proof.preB q6 _ _ _ 250 250 q121
                                     have q473 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q472 rfl
                                     have q474 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q471 q473
                                     have q475 := RankCircuits.Cash.Proof.preL q6 _ _ _ 500 (@RankCircuits.Cash.Proof.epsL ℝ q19 q434)
                                     have q476 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q475 rfl
                                     have q477 := @RankCircuits.Cash.Proof.ajs ℝ q19 q449 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                     let q478 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q426
                                     have q479 := Grains.Proof.invert q433 q478 q441 q449 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q449) q474 (@RankCircuits.Cash.Proof.normAtom ℝ q19
                                       (q433⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q418 rfl) q476 q477
                                     have q480 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q19 q448) (@Eq.refl Bool true)
                                     have q481 := @RankCircuits.Cash.Proof.aj ℝ q19 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q448)
                                     have q482 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q148 q480 q481
                                     have q483 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q452 (RankCircuits.Cash.Proof.heqMul _ _ _ q479 q482) (@RankCircuits.Cash.Proof.left0 ℝ _ q449 _ _ _ _
                                       (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q449 _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q448 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                     have q484 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q19 q25) rfl
                                     have q485 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q24 _ q22 _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q6 q387 _ q387 500 400
                                       (@RankCircuits.Cash.Proof.epsR ℝ q19 q387))) rfl
                                     let q486 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q25
                                     have q487 := @RankCircuits.Cash.Proof.ajs ℝ q19 q486 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q423)
                                     have q488 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q484 q485 q487
                                     have q489 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q483 q395 q488
                                     have q491 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q419 rfl
                                     have q492 := RankCircuits.Cash.Proof.preR q24 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q19 q22)
                                     have q493 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q492 rfl
                                     have q494 := RankCircuits.Cash.Proof.preB q6 _ _ _ 400 100 q121
                                     have q495 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q24 _ _ _ 1 q494) rfl
                                     have q496 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q493 q495 (@RankCircuits.Cash.Proof.aj ℝ q19 q486 q429)
                                     have q497 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q491 q496 (@RankCircuits.Cash.Proof.aj ℝ _ q422 _)
                                     have q499 := Grains.Proof.step _ _ _ q15 (@Grains.Proof.head q24 q6 1000000 _ (@Grains.Proof.tail q4 q24 64 _ q14)) 100 500 _ 400 _ _ (Grains.Proof.nil q6) rfl
                                     have q500 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q12 q13) (Grains.Proof.head _ _ _ _ q14) 1 0 _ 399999999 (RankCircuits.Cash.Proof.pre q6 100 RankCircuits.Cash.Proof.eps) q426 q499 rfl
                                     let q501 := RankCircuits.Cash.Proof.pre q24 1 (RankCircuits.Cash.Proof.pre q6 100 RankCircuits.Cash.Proof.eps)
                                     have q502 := Grains.Proof.step _ _ _ q12 q13 0 0 _ 25599999936 q501 q426 q500 rfl
                                     have q503 := Grains.Proof.step _ _ _ q11 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                       (Scale.grain P.s))))) 0 0 _ 819199997952 q501 q426 q502 rfl
                                     have q504 := Grains.Proof.step _ _ _ q10 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 26214399934464 q501 q426 q503 rfl
                                     have q505 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q9 0 0 _ 26214399934464 q501 q426 q504 rfl
                                     have q506 := Grains.Proof.repay 1000000 26214399934464 13 q501 q426 (RankCircuits.Cash.Proof.node q478 (RankCircuits.Cash.Proof.leaf
                                       ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q501)) (Grains.Proof.b_one 1000000 rfl) q505 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ q478)
                                     have q507 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q19 q426) rfl
                                     have q508 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q19 q501) rfl
                                     let q509 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q426
                                     let q510 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q501
                                     have q511 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q507 q508 (@RankCircuits.Cash.Proof.aj ℝ q19 q509 q510)
                                     have q512 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q506 q33 q511
                                     have q513 := Grains.Proof.step _ _ _ q15 (@Grains.Proof.head q24 q6 1000000 _ (@Grains.Proof.tail q4 q24 64 _ q14)) 0 500 _ 500 _ _ (Grains.Proof.nil q6) rfl
                                     have q514 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q12 q13) (Grains.Proof.head _ _ _ _ q14) 1 0 _ 499999999 RankCircuits.Cash.Proof.eps q426 q513 rfl
                                     have q515 := Grains.Proof.step _ _ _ q12 q13 0 0 _ 31999999936 q265 q426 q514 rfl
                                     have q516 := Grains.Proof.step _ _ _ q11 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                       (Scale.grain P.s))))) 0 0 _ 1023999997952 q265 q426 q515 rfl
                                     have q517 := Grains.Proof.step _ _ _ q10 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 32767999934464 q265 q426 q516 rfl
                                     have q518 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q9 0 0 _ 32767999934464 q265 q426 q517 rfl
                                     have q519 := Grains.Proof.repay 1000000 32767999934464 13 q265 q426 (RankCircuits.Cash.Proof.node q478 (RankCircuits.Cash.Proof.leaf
                                       ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q265)) (Grains.Proof.b_one 1000000 rfl) q518 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ q478)
                                     have q520 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q19 q265) rfl
                                     let q521 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q265
                                     have q522 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q507 q520 (@RankCircuits.Cash.Proof.aj ℝ q19 q509 q521)
                                     have q523 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q519 q33 q522
                                     have q524 := @RankCircuits.Cash.Proof.aLeaf ℝ q19 q426 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                     let q525 := RankCircuits.Cash.Proof.node q521 q510
                                     have q526 := @RankCircuits.Cash.Proof.aj ℝ q19 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q426) q525
                                     have q527 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q524 (@RankCircuits.Cash.Proof.ajs ℝ q19 q510 q521) q526
                                     have q528 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q512 q523 q527
                                     have q529 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q418 rfl
                                     have q530 := @RankCircuits.Cash.Proof.aLeaf ℝ q19 q426 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                       (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                     have q531 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q530 (@RankCircuits.Cash.Proof.aj ℝ q19 q478 q525)
                                     have q532 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q528 q529 q531
                                     have q534 := fun (q1 : ¬q2 + q3 / q5 + 1 / q7 ≤ Db.rkey p (Catalog.Fork.i f) + Scale.slack P.s q8) => have q87 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q86
                                       (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q120 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q87 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q17 rfl) q119 :);
                                       have q152 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q120 (RankCircuits.Cash.Proof.heqMul _ _ _ q147 q151) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                       (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.left1 ℝ _ _ q116 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q115 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q177 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q152 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q18 rfl) q176 :);
                                       have q216 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q177 (RankCircuits.Cash.Proof.heqMul _ _ _ q197 q206) q215 :);
                                       have q244 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q216 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q57 rfl) q243 :);
                                       have q262 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q244 (RankCircuits.Cash.Proof.heqMul _ _ _ q256 q252) q261 :);
                                       have q289 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q262 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q263 rfl) q288 :);
                                       have q306 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q289 (RankCircuits.Cash.Proof.heqMul _ _ _ q293 q299) q305 :);
                                       have q324 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q57 rfl) q306 q323 :); have q351 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q324
                                       (RankCircuits.Cash.Proof.heqMul _ _ _ q330 q337) q350 :); have q361 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q56 q351 q360 :);
                                       have q373 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q18 rfl) q361 q372 :);
                                       have q417 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q373 q408 q416 :); have q432 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q417
                                       (Grains.Proof.pos (⟨1, 0, 0⟩) _ q418 rfl) q431 :); have q490 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q432 q489
                                       (@RankCircuits.Cash.Proof.both ℝ _ _ q429 _ q486 q422 _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q422 q424 _ _ q422 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q423 _ _ (@Eq.refl Bool true))
                                       (@RankCircuits.Cash.Proof.azr ℝ _ q422)) (@RankCircuits.Cash.Proof.ajs ℝ _ q429 q486) (@RankCircuits.Cash.Proof.aj ℝ _ q422 _)) :);
                                       have q498 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q17 rfl) q490 q497 :);
                                       have q533 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q498 q532 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q478 q525 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q426 _ _
                                       (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.both ℝ _ q413 _ q521 q510 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q265 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q501 _ _
                                       (@Eq.refl Bool true)) q79) q79) :); (RankCircuits.Cash.Proof.hfalse q533 :)
                                     exact Classical.byContradiction q534))
    · refine ⟨?_,(Cabinet.small_key hi).fits.prod hf.small.fits⟩
      rw [SlotList.size_prod]
      change (SlotList.single (.key f.i : P.C.tokens.Slot)).size + _ ≤ _
      rw [SlotList.size_single]
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := SlotList.size (Bundle.slots (Catalog.Fork.input f))
       let q3 := P.s.M
       have q4 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
       have q5 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q4
       have q6 := Grains.Proof.lower _ _ _ q5 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
       have q7 := Grains.Proof.lower _ _ _ q6 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
       have q8 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
       have q9 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
       have q10 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q7 q8) (Grains.Proof.head _ _ _ _ q9)
       have q11 := Grains.Proof.pre_pos _ 1 _ q10 Grains.Proof.eps_pos
       let q12 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       have q13 := @RankCircuits.Cash.Proof.epsL ℝ q12 RankCircuits.Cash.Proof.eps
       let q14 : ℝ := Nat.cast q3
       have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 1 1 q13) rfl
       have q16 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q15
       have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 2 2 q13) rfl
       have q18 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q16 q17
       have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 4 1 q13) rfl
       have q20 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q18 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q14) q19
       have q21 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q12 q3 5) q20
       have q22 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q21 (@RankCircuits.Cash.Proof.normOne ℝ q12) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       have q23 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q24 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 (RankCircuits.Cash.Proof.pre q14 5 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q25 := @RankCircuits.Cash.Proof.azl ℝ q12 RankCircuits.Cash.Proof.z
       have q26 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q23 q24 q25
       have q27 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast (q3 ^ 5)) RankCircuits.Cash.Proof.eps) _ _ q22 q26
       have q28 := Eq.trans (@RankCircuits.Cash.Rules.castNatAdd ℝ q12 1 q2) (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ _ 1) (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
         (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
       let q29 : ℝ := Nat.cast q2
       let q30 := RankCircuits.Cash.Proof.pre q29 1 RankCircuits.Cash.Proof.eps
       let q31 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q30
       have q32 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q23 (@RankCircuits.Cash.Proof.azl ℝ q12 q31)
       have q33 := @RankCircuits.Cash.Proof.aj ℝ q12 q31 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q14 5 RankCircuits.Cash.Proof.eps))
       have q34 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q28 q27 (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q32 q33)
       have q36 := @RankCircuits.Cash.Proof.sendCmp ℝ q12 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (SlotList.size (Bundle.slots (Catalog.Fork.input f))) q3 size
       have q37 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q38 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q30
       have q39 := @RankCircuits.Cash.Proof.normNeg ℝ _ q29 q31 q38 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q29) q37
       have q40 := @RankCircuits.Cash.Proof.ajs ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q14 1 RankCircuits.Cash.Proof.eps)) q38
       have q41 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q14) q39 q40
       have q43 := @RankCircuits.Cash.Proof.epsR ℝ q12 (RankCircuits.Cash.Proof.pre q14 1 RankCircuits.Cash.Proof.eps)
       have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 rfl
       have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 1 4 q13) rfl
       have q46 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q44 q45 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       have q48 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q7 q8) (Grains.Proof.head _ _ _ _ q9) 0 4 _ 4 _ _ (Grains.Proof.nil q14) rfl
       let q49 := RankCircuits.Cash.Proof.pre q14 4 RankCircuits.Cash.Proof.eps
       have q50 := Grains.Proof.step _ _ _ q7 q8 0 0 _ 256 RankCircuits.Cash.Proof.eps q49 q48 rfl
       have q51 := Grains.Proof.step _ _ _ q6 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 8192 RankCircuits.Cash.Proof.eps q49 q50 rfl
       have q52 := Grains.Proof.step _ _ _ q5 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 262144 RankCircuits.Cash.Proof.eps q49 q51 rfl
       have q53 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q4 0 0 _ 262144 RankCircuits.Cash.Proof.eps q49 q52 rfl
       let q54 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q49
       have q55 := Grains.Proof.repay 1000000 262144 13 RankCircuits.Cash.Proof.eps q49 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
         ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q54) (Grains.Proof.b_one 1000000 rfl) q53 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q56 := @RankCircuits.Cash.Proof.hpos ℝ q12 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
       have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨0, 1, 0⟩) q13 rfl
       have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q49) rfl
       have q59 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
         ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q49)
       have q60 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q57 q58 q59
       have q61 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q55 q56 q60
       have q62 := Grains.Proof.pre_pos _ 4 _ q10 Grains.Proof.eps_pos
       have q63 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q62 rfl
       have q64 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q54
       have q65 := @RankCircuits.Cash.Proof.aLeaf ℝ q12 q49 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
       have q66 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q61 q63 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q65 q64)
       have q68 := fun (q1 : ¬1 + q2 ≤ q3 ^ 5) => have q35 := (RankCircuits.Cash.Proof.certify _ _ _ _ q34 (@RankCircuits.Cash.Proof.sendGap ℝ _ ℕ _ _ _ rfl (@RankCircuits.Cash.Proof.negLE ℕ _ _ _ q1)) :);
         have q42 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q35 (RankCircuits.Cash.Proof.certify _ _ _ _ q41 q36) (@RankCircuits.Cash.Proof.both ℝ _ q31 _ q38 _ _ _ _ q37 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
         (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); have q47 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.ge _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q11 rfl) q42 q46 :);
         have q67 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q47 q66 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q54 _ _ _ q23 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q49 _ _ rfl) q25) :);
         (RankCircuits.Cash.Proof.hfalse q67 :)
       exact Classical.byContradiction q68)

set_option maxHeartbeats 4000000 in
theorem upper (c : Ctx P.C.tokens.Sym) (small : B.Small c.toSlotList)
    {r : c.I → ℝ} (h : ∀ i, |r i| ≤ 1) :
    p ⟨c, none, r, 0⟩ ≤ (∑ i, r i * p.rate (c.slot i)) + (P.s.M : ℝ)⁻¹ := by
  let a := s.mask.play.ctx c
  refine (e ⟨c,r,0⟩ small).le.trans ((x.sound.blank_bound a
    (n.ready.has small.fits (by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 : ℝ := Nat.cast (SlotList.size c.toSlotList)
                                 let q3 : ℝ := Nat.cast (Scale.T P.s)
                                 let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                 have q5 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                 have q6 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q5) rfl
                                 have q7 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)) q6
                                 have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 2 q5) rfl
                                 have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 4 4 q5) rfl
                                 have q10 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q7 q8) q9
                                 have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 8 1 q5) rfl
                                 have q12 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q10 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) q11
                                 have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 9 9 q5) rfl
                                 have q14 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q12 q13
                                 have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 18 18 q5) rfl
                                 have q16 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q14 q15
                                 have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 36 1 q5) rfl
                                 have q18 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q16 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) q17
                                 have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 37 37 q5) rfl
                                 have q20 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q18 q19
                                 have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 74 1 q5) rfl
                                 have q22 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q20 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) q21
                                 have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 75 75 q5) rfl
                                 have q24 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q22 q23
                                 have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 150 150 q5) rfl
                                 have q26 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q24 q25
                                 let q27 := RankCircuits.Cash.Proof.pre q3 300 RankCircuits.Cash.Proof.eps
                                 have q28 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q29 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q26 q28) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                 let q31 : ℝ := Nat.cast P.s.M
                                 have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q31 _ _ _ 2 2 q5) rfl
                                 have q33 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ _ 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _))
                                   (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ _ _ _ _ 1 1 q5) rfl)) q32
                                 have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q31 _ _ _ 4 1 q5) rfl
                                 have q35 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q33 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q31) q34
                                 have q36 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q4 P.s.M 5) q35
                                 have q37 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q38 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q37
                                 let q39 := RankCircuits.Cash.Proof.pre q31 5 RankCircuits.Cash.Proof.eps
                                 have q40 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q39) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps))
                                 have q41 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q36 q38 q40
                                 have q42 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (SlotList.size c.toSlotList) (P.s.M ^ 5) (Cabinet.Small.size small)
                                 have q44 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                 have q45 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q44
                                 have q46 := Grains.Proof.lower _ _ _ q45 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                 have q47 := Grains.Proof.lower _ _ _ q46 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                 have q48 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                 have q49 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                 have q50 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q47 q48) (Grains.Proof.head _ _ _ _ q49)
                                 have q51 := Grains.Proof.step _ _ _ q50 (@Grains.Proof.head q31 q3 1000000 _ (@Grains.Proof.tail _ q31 64 _ q49)) 0 300 _ 300 _ _ (Grains.Proof.nil q3) rfl
                                 have q52 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q47 q48) (Grains.Proof.head _ _ _ _ q49) 5 0 _ 299999995 RankCircuits.Cash.Proof.eps q27 q51 rfl
                                 have q53 := Grains.Proof.step _ _ _ q47 q48 0 0 _ 19199999680 q39 q27 q52 rfl
                                 have q54 := Grains.Proof.step _ _ _ q46 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 614399989760 q39 q27 q53 rfl
                                 have q55 := Grains.Proof.step _ _ _ q45 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 19660799672320 q39 q27 q54 rfl
                                 have q56 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 19660799672320 q39 q27 q55 rfl
                                 let q57 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q27
                                 have q58 := Grains.Proof.repay 1000000 19660799672320 13 q39 q27 (RankCircuits.Cash.Proof.node q57 (RankCircuits.Cash.Proof.leaf
                                   ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q39)) (Grains.Proof.b_one 1000000 rfl) q56 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                 have q59 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                 have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                   (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q27) rfl
                                 have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                   (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q39) rfl
                                 let q62 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q39
                                 have q63 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q27) q62
                                 have q64 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q60 q61 q63
                                 have q65 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q58 q59 q64
                                 have q66 := Grains.Proof.lower _ _ _ q50 (@Grains.Proof.head q31 q3 1000000 _ (@Grains.Proof.tail _ q31 64 _ q49))
                                 have q67 := Grains.Proof.pre_pos _ 300 _ q66 Grains.Proof.eps_pos
                                 have q68 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q67 rfl
                                 have q69 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q27 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                   (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                 have q70 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q69 (@RankCircuits.Cash.Proof.aj ℝ q4 q57 q62)
                                 have q71 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q65 q68 q70
                                 have q73 := fun (q1 : ¬q2 ≤ q3 ^ 300) => have q30 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q29 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                   have q43 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q30 (RankCircuits.Cash.Proof.certify _ _ _ _ q41 q42) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q37
                                   (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q72 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q43 q71
                                   (@RankCircuits.Cash.Proof.both ℝ _ _ _ q57 q62 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q27 _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q39 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
                                   (RankCircuits.Cash.Proof.hfalse q72 :)
                                 exact Classical.byContradiction q73))) r h).trans ?_)
  change ∑ i, (r i * wrate (s.mask.play.slot (c.slot i)) + werr (s.mask.play.slot (c.slot i))) ≤ _
  refine (sum_add_err (g := fun i => r i * p.rate (c.slot i)) (r := 1 / (P.s.T : ℝ)^400) ?_).trans
    (add_le_add le_rfl (by change (c.toSlotList.size : ℝ) * _ ≤ _; (set_option backward.isDefEq.respectTransparency false in
                                                                    let q2 : ℝ := Nat.cast (SlotList.size c.toSlotList)
                                                                    let q3 : ℝ := Nat.cast (Scale.T P.s)
                                                                    let q4 := q3 ^ 400
                                                                    let q5 : ℝ := Nat.cast P.s.M
                                                                    let q6 := q5⁻¹
                                                                    let q7 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                    let q8 := RankCircuits.Cash.Proof.pre q4⁻¹ 1 RankCircuits.Cash.Proof.eps
                                                                    have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q7 q8) (@Eq.refl Bool true)
                                                                    have q10 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q7) (@RankCircuits.Cash.Proof.normAtom ℝ q7 (q4⁻¹)) q9
                                                                    have q11 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q7 1 q4) q10
                                                                    have q12 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q8)
                                                                    have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 (@Eq.refl Bool true)
                                                                    have q14 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q2) q11 q13
                                                                    let q15 := RankCircuits.Cash.Proof.pre q6 1 RankCircuits.Cash.Proof.eps
                                                                    have q16 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                    have q17 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q6) q16
                                                                    let q18 := RankCircuits.Cash.Proof.pre q2 1 q8
                                                                    have q19 := @RankCircuits.Cash.Proof.ajs ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q18) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q15)
                                                                    have q20 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q14 q17 q19
                                                                    have q22 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                                    have q23 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q22
                                                                    have q24 := Grains.Proof.lower _ _ _ q23 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                                    have q25 := Grains.Proof.lower _ _ _ q24 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                    have q26 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                    have q27 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                    have q28 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q25 q26) (Grains.Proof.head _ _ _ _ q27)
                                                                    have q29 := Grains.Proof.lower _ _ _ q28 (@Grains.Proof.head q5 q3 1000000 _ (@Grains.Proof.tail _ q5 64 _ q27))
                                                                    have q30 := Grains.Proof.pre_pos _ 400 _ q29 Grains.Proof.eps_pos
                                                                    have q31 := RankCircuits.Cash.Proof.preR q3 _ _ _ 400 (@RankCircuits.Cash.Proof.epsR ℝ q7 q15)
                                                                    have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q31 rfl
                                                                    have q33 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q18 RankCircuits.Cash.Proof.eps q18 400 (@RankCircuits.Cash.Proof.epsR ℝ q7 q18)
                                                                    have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 (@Eq.refl Bool true)
                                                                    let q35 := RankCircuits.Cash.Proof.pre q3 400 q15
                                                                    let q36 := RankCircuits.Cash.Proof.pre q3 400 q18
                                                                    have q37 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q35) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q36)
                                                                    have q38 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q32 q34 q37
                                                                    have q40 := @RankCircuits.Cash.Proof.epsL ℝ q7 RankCircuits.Cash.Proof.eps
                                                                    have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q40) rfl
                                                                    have q42 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)) q41
                                                                    have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 1 q40) rfl
                                                                    have q44 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q42 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q3) q43
                                                                    have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 3 3 q40) rfl
                                                                    have q46 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q44 q45
                                                                    have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 6 6 q40) rfl
                                                                    have q48 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q46 q47
                                                                    have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 12 12 q40) rfl
                                                                    have q50 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q48 q49
                                                                    have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 24 1 q40) rfl
                                                                    have q52 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q50 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q3) q51
                                                                    have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 25 25 q40) rfl
                                                                    have q54 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q52 q53
                                                                    have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 50 50 q40) rfl
                                                                    have q56 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q54 q55
                                                                    have q57 := RankCircuits.Cash.Proof.preB q3 _ _ _ 100 100 q40
                                                                    have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 rfl
                                                                    have q59 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q56 q58
                                                                    have q60 := RankCircuits.Cash.Proof.preB q3 _ _ _ 200 200 q40
                                                                    have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
                                                                    have q62 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q59 q61
                                                                    have q63 := RankCircuits.Cash.Proof.preL q3 _ _ _ 400 (@RankCircuits.Cash.Proof.epsL ℝ q7 q8)
                                                                    have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q63 rfl
                                                                    have q65 := @RankCircuits.Cash.Proof.ajs ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 400 q8)) (RankCircuits.Cash.Proof.leaf
                                                                      ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                    have q66 := Grains.Proof.invert _ _ _ _ _ q62 (@RankCircuits.Cash.Proof.normAtom ℝ q7 (q4⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q30 rfl) q64 q65
                                                                    have q67 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q8 RankCircuits.Cash.Proof.eps q8 1 (@RankCircuits.Cash.Proof.epsR ℝ q7 q8)
                                                                    let q68 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                                                                    have q69 := @RankCircuits.Cash.Proof.preL ℝ _ q3 q8 q68 q18 400 q67
                                                                    have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q69 (@Eq.refl Bool true)
                                                                    have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q7 q68) (@Eq.refl Bool true)
                                                                    let q72 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q68
                                                                    have q73 := @RankCircuits.Cash.Proof.aj ℝ q7 q72 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q36)
                                                                    have q74 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q71 q70 q73
                                                                    have q76 := Grains.Proof.pre_pos _ 1 _ q28 Grains.Proof.eps_pos
                                                                    have q77 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q35 RankCircuits.Cash.Proof.eps q35 1 (@RankCircuits.Cash.Proof.epsR ℝ q7 q35)
                                                                    have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q77 (@Eq.refl Bool true)
                                                                    have q79 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q68 RankCircuits.Cash.Proof.eps q68 1 (@RankCircuits.Cash.Proof.epsR ℝ q7 q68)
                                                                    have q80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q79 (@Eq.refl Bool true)
                                                                    let q81 := RankCircuits.Cash.Proof.pre q5 1 q35
                                                                    let q82 := RankCircuits.Cash.Proof.pre q5 1 q68
                                                                    have q83 := @RankCircuits.Cash.Proof.ajs ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q81) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q82)
                                                                    have q84 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q78 q80 q83
                                                                    have q86 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q15)
                                                                    have q87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q86 rfl
                                                                    have q88 := @RankCircuits.Cash.Proof.ajs ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 1 q15)) (RankCircuits.Cash.Proof.leaf
                                                                      ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                    have q89 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q5) (@RankCircuits.Cash.Proof.normAtom ℝ q7 q6) (Grains.Proof.pos
                                                                      (⟨1, 0, 0⟩) _ q76 rfl) q87 q88
                                                                    let q90 := RankCircuits.Cash.Proof.pre q3 400 RankCircuits.Cash.Proof.eps
                                                                    have q91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q7 q90) rfl
                                                                    have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q5 _ _ _ 1 q31) rfl
                                                                    have q93 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q90) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q81)
                                                                    have q94 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q91 q92 q93
                                                                    have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 2 2 q40) rfl
                                                                    have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 1 1 q40) rfl
                                                                    have q98 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q5 _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q5)) q97
                                                                    have q99 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q98 q96
                                                                    have q100 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 4 1 q40) rfl
                                                                    have q101 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q99 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q5) q100
                                                                    have q102 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q7 P.s.M 5) q101
                                                                    have q103 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                    let q104 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q68
                                                                    have q105 := @RankCircuits.Cash.Proof.normNeg ℝ _ q2 q72 q104 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q2) q103
                                                                    have q106 := @RankCircuits.Cash.Proof.ajs ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 5 RankCircuits.Cash.Proof.eps)) q104
                                                                    have q107 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q102 q105 q106
                                                                    have q108 := @RankCircuits.Cash.Proof.sendCmp ℝ q7 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (SlotList.size c.toSlotList) (P.s.M ^ 5)
                                                                      (Cabinet.Small.size small)
                                                                    have q109 := RankCircuits.Cash.Proof.certify _ _ _ _ q107 q108
                                                                    have q110 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q79 rfl
                                                                    have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 5 1 q40) rfl
                                                                    let q112 := RankCircuits.Cash.Proof.pre q5 6 RankCircuits.Cash.Proof.eps
                                                                    have q113 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q82) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q112)
                                                                    have q114 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q110 q111 q113
                                                                    have q115 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q109 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q76 rfl) q114
                                                                    have q117 := Grains.Proof.step _ _ _ q28 (@Grains.Proof.head q5 q3 1000000 _ (@Grains.Proof.tail _ q5 64 _ q27)) 0 400 _ 400 _ _ (Grains.Proof.nil q3) rfl
                                                                    have q118 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q25 q26) (Grains.Proof.head _ _ _ _ q27) 6 0 _ 399999994 RankCircuits.Cash.Proof.eps q90 q117 rfl
                                                                    have q119 := Grains.Proof.step _ _ _ q25 q26 0 0 _ 25599999616 q112 q90 q118 rfl
                                                                    have q120 := Grains.Proof.step _ _ _ q24 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                      (Scale.grain P.s))))) 0 0 _ 819199987712 q112 q90 q119 rfl
                                                                    have q121 := Grains.Proof.step _ _ _ q23 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                      (Scale.grain P.s)))) 0 0 _ 26214399606784 q112 q90 q120 rfl
                                                                    have q122 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q22 0 0 _ 26214399606784 q112 q90 q121 rfl
                                                                    let q123 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q90
                                                                    have q124 := Grains.Proof.repay 1000000 26214399606784 13 q112 q90 (RankCircuits.Cash.Proof.node q123 (RankCircuits.Cash.Proof.leaf
                                                                      ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q112)) (Grains.Proof.b_one 1000000 rfl) q122 rfl
                                                                      (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                    have q125 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                                    have q126 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                      (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q90) rfl
                                                                    have q127 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                                      (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q112) rfl
                                                                    let q128 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q112
                                                                    have q129 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q90) q128
                                                                    have q130 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q126 q127 q129
                                                                    have q131 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q124 q125 q130
                                                                    have q132 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q30 rfl
                                                                    have q133 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q90 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                      (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                      (⟨1, 0, 0⟩) rfl
                                                                    have q134 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q133 (@RankCircuits.Cash.Proof.aj ℝ q7 q123 q128)
                                                                    have q135 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q131 q132 q134
                                                                    have q137 := fun (q1 : ¬q2 * (1 / q4) ≤ q6) => have q21 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q20
                                                                      (@RankCircuits.Cash.Proof.negLE ℝ _ _ q6 q1) :); have q39 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q21 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q30 rfl) q38 :);
                                                                      have q75 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q39 (RankCircuits.Cash.Proof.heqMul _ _ _ q66 q74)
                                                                      (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ q72 _ (@RankCircuits.Cash.Proof.right1 ℝ _ q72 _ _ _ q72 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q36 _ _ (@Eq.refl Bool true))
                                                                      (@RankCircuits.Cash.Proof.azr ℝ _ q72)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q72)) :); have q85 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q75
                                                                      (Grains.Proof.pos (⟨1, 0, 0⟩) _ q76 rfl) q84 :); have q95 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q85
                                                                      (RankCircuits.Cash.Proof.heqMul _ _ _ q89 q94) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                      (@RankCircuits.Cash.Proof.cLeaf ℝ _ q81 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) :);
                                                                      have q116 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q95 q115 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
                                                                      (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q82 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
                                                                      (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q136 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q116 q135
                                                                      (@RankCircuits.Cash.Proof.both ℝ _ _ _ q123 q128 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q90 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q112 _ _
                                                                      (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q136 :)
                                                                    exact Classical.byContradiction q137)))
  intro i
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := (Mask.play s.mask).slot (c.slot i)
   let q3 := wrate q2
   let q4 := werr q2
   let q5 := Db.rate p (c.slot i)
   let q6 : ℝ := Nat.cast (Scale.T P.s)
   let q7 := q6 ^ 400
   have q8 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q9 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q8
   have q10 := Grains.Proof.lower _ _ _ q9 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q11 := Grains.Proof.lower _ _ _ q10 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q12 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q13 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q14 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q11 q12) (Grains.Proof.head _ _ _ _ q13)
   have q15 := Grains.Proof.lower _ _ _ q14 (@Grains.Proof.head _ q6 1000000 _ (@Grains.Proof.tail _ _ 64 _ q13))
   have q16 := Grains.Proof.pre_pos _ 500 _ q15 Grains.Proof.eps_pos
   let q17 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q18 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q17 (r i))
   let q19 := RankCircuits.Cash.Proof.pre (r i) 1 RankCircuits.Cash.Proof.eps
   have q20 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q21 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q17 (r i)) q20
   let q22 := RankCircuits.Cash.Proof.pre |r i| 1 RankCircuits.Cash.Proof.eps
   let q23 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q22
   let q24 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q19
   have q25 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q17 (|r i|)) q21 (@RankCircuits.Cash.Proof.ajs ℝ q17 q23 q24)
   have q26 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q25 (And.left q18)
   let q27 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
   have q28 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q29 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q17 q3) q28
   let q30 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
   let q31 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q30
   let q32 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q27
   have q33 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q17 q5) q29 (@RankCircuits.Cash.Proof.aj ℝ q17 q31 q32)
   have q34 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q35 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q36 := @RankCircuits.Cash.Proof.azl ℝ q17 RankCircuits.Cash.Proof.z
   let q37 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q30
   let q38 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q27
   have q39 := @RankCircuits.Cash.Proof.both ℝ _ q31 q32 q37 q38 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q34 q35 q36
   let q40 := q5 - q3
   let q41 := |q40|
   let q42 := RankCircuits.Cash.Proof.pre q41 1 RankCircuits.Cash.Proof.eps
   let q43 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q42
   let q44 := RankCircuits.Cash.Proof.node q37 q38
   have q45 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q17 q41) (RankCircuits.Cash.Proof.normNeg _ _ _ q33 q39) (@RankCircuits.Cash.Proof.aj ℝ q17 q43 q44)
   let q46 := |q40|
   let q47 := -q40
   have q48 := @And.right (0 ≤ q46) (q40 ≤ q46 ∧ q47 ≤ q46 ∧ (q46 = q40 ∨ q46 = q47)) (@RankCircuits.Cash.Rules.abs_rule ℝ q17 q40)
   have q49 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q45 (And.left q48)
   have q50 := @RankCircuits.Cash.Proof.preL ℝ _ (r i) RankCircuits.Cash.Proof.eps q30 q30 1 (@RankCircuits.Cash.Proof.epsL ℝ q17 q30)
   have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q50 (@Eq.refl Bool true)
   have q52 := @RankCircuits.Cash.Proof.preL ℝ _ (r i) RankCircuits.Cash.Proof.eps q27 q27 1 (@RankCircuits.Cash.Proof.epsL ℝ q17 q27)
   have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q52 (@Eq.refl Bool true)
   let q54 := RankCircuits.Cash.Proof.pre (r i) 1 q30
   let q55 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q54
   let q56 := RankCircuits.Cash.Proof.pre (r i) 1 q27
   let q57 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q56
   have q58 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q51 q53 (@RankCircuits.Cash.Proof.ajs ℝ q17 q55 q57)
   have q59 := @RankCircuits.Cash.Proof.preL ℝ _ (r i) RankCircuits.Cash.Proof.eps q42 q42 1 (@RankCircuits.Cash.Proof.epsL ℝ q17 q42)
   have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q59 (@Eq.refl Bool true)
   let q61 := RankCircuits.Cash.Proof.pre (r i) 1 q42
   have q62 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q61) (RankCircuits.Cash.Proof.node q57 q55)
   have q63 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q60 q58 q62
   have q64 := RankCircuits.Cash.Proof.preR q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q17 q22)
   have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q64 rfl
   have q66 := RankCircuits.Cash.Proof.preR q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q17 q22)
   have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q66 (@Eq.refl Bool true)
   let q68 := RankCircuits.Cash.Proof.pre q5 1 q22
   let q69 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q68
   let q70 := RankCircuits.Cash.Proof.pre q3 1 q22
   let q71 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q70
   have q72 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q65 q67 (@RankCircuits.Cash.Proof.aj ℝ q17 q69 q71)
   have q73 := RankCircuits.Cash.Proof.preR q41 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q17 q22)
   have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q73 (@Eq.refl Bool true)
   let q75 := RankCircuits.Cash.Proof.pre q41 1 q22
   let q76 := RankCircuits.Cash.Proof.node q69 q71
   have q77 := @RankCircuits.Cash.Proof.ajs ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q75) q76
   have q78 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q74 q72 q77
   have q79 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q63 q78 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q76 _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q69 q71 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q71)
     (@RankCircuits.Cash.Proof.aj ℝ _ q69 _)) (@RankCircuits.Cash.Proof.left1 ℝ _ q57 q55 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q55 _) (@RankCircuits.Cash.Proof.aj ℝ _ q57 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q80 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q26 q49 q79
   have q81 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q70 RankCircuits.Cash.Proof.eps q70 500 (@RankCircuits.Cash.Proof.epsR ℝ q17 q70)
   have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q81 (@Eq.refl Bool true)
   have q83 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q61 RankCircuits.Cash.Proof.eps q61 500 (@RankCircuits.Cash.Proof.epsR ℝ q17 q61)
   have q84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q83 (@Eq.refl Bool true)
   let q85 := RankCircuits.Cash.Proof.pre q6 500 q70
   let q86 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q85
   let q87 := RankCircuits.Cash.Proof.pre q6 500 q61
   let q88 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q87
   have q89 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q82 q84 (@RankCircuits.Cash.Proof.aj ℝ q17 q86 q88)
   have q90 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q68 RankCircuits.Cash.Proof.eps q68 500 (@RankCircuits.Cash.Proof.epsR ℝ q17 q68)
   have q91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q90 (@Eq.refl Bool true)
   let q92 := RankCircuits.Cash.Proof.pre q6 500 q68
   let q93 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q92
   let q94 := RankCircuits.Cash.Proof.node q86 q88
   have q95 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q91 q89 (@RankCircuits.Cash.Proof.aj ℝ q17 q93 q94)
   have q96 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q54 RankCircuits.Cash.Proof.eps q54 500 (@RankCircuits.Cash.Proof.epsR ℝ q17 q54)
   have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q96 (@Eq.refl Bool true)
   have q98 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q75 RankCircuits.Cash.Proof.eps q75 500 (@RankCircuits.Cash.Proof.epsR ℝ q17 q75)
   have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q98 (@Eq.refl Bool true)
   let q100 := RankCircuits.Cash.Proof.pre q6 500 q54
   let q101 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q100
   let q102 := RankCircuits.Cash.Proof.pre q6 500 q75
   let q103 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q102
   have q104 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q97 q99 (@RankCircuits.Cash.Proof.aj ℝ q17 q101 q103)
   have q105 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q56 RankCircuits.Cash.Proof.eps q56 500 (@RankCircuits.Cash.Proof.epsR ℝ q17 q56)
   have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q105 (@Eq.refl Bool true)
   let q107 := RankCircuits.Cash.Proof.pre q6 500 q56
   have q108 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q107) (RankCircuits.Cash.Proof.node q101 q103)
   have q109 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q106 q104 q108
   have q110 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q95 q109 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q111 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q80 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q16 rfl) q110
   have q112 := Grains.Proof.pre_pos _ 400 _ q15 Grains.Proof.eps_pos
   have q113 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q50 rfl
   let q114 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q19
   have q115 := @RankCircuits.Cash.Proof.normMul ℝ _ (r i) q5 q114 q31 q55 (@RankCircuits.Cash.Proof.normAtom ℝ q17 (r i)) (@RankCircuits.Cash.Proof.normAtom ℝ q17 q5) q113
   let q116 := RankCircuits.Cash.Proof.pre q7⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q17 q116) (@Eq.refl Bool true)
   have q118 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q17) (@RankCircuits.Cash.Proof.normAtom ℝ q17 (q7⁻¹)) q117
   have q119 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q17 1 q7) q118
   let q120 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q116
   have q121 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q115 q119 (@RankCircuits.Cash.Proof.ajs ℝ q17 q55 q120)
   have q122 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q116 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q123 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q124 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q116
   let q125 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q54
   have q126 := @RankCircuits.Cash.Proof.both ℝ _ q120 q55 q124 q125 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q122 q123 q36
   have q127 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q52 rfl
   let q128 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q56
   have q129 := @RankCircuits.Cash.Proof.normMul ℝ _ (r i) q3 q114 q38 q128 (@RankCircuits.Cash.Proof.normAtom ℝ q17 (r i)) (@RankCircuits.Cash.Proof.normAtom ℝ q17 q3) q127
   let q130 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
   let q131 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q130
   have q132 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q129 (@RankCircuits.Cash.Proof.normAtom ℝ q17 q4) (@RankCircuits.Cash.Proof.ajs ℝ q17 q128 q131)
   have q133 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.node q131 q124) (RankCircuits.Cash.Proof.node q128 q125)
   have q134 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q17 q131 q124) (@RankCircuits.Cash.Proof.aj ℝ q17 q128 q125) q133
   have q135 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q132 (RankCircuits.Cash.Proof.normNeg _ _ _ q121 q126) q134
   have q137 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q130 RankCircuits.Cash.Proof.eps q130 400 (@RankCircuits.Cash.Proof.epsR ℝ q17 q130)
   have q138 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q137 (@Eq.refl Bool true)
   have q139 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q116 RankCircuits.Cash.Proof.eps q116 400 (@RankCircuits.Cash.Proof.epsR ℝ q17 q116)
   have q140 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q139 (@Eq.refl Bool true)
   let q141 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 400 q130)
   let q142 := RankCircuits.Cash.Proof.pre q6 400 q116
   let q143 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q142
   have q144 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q138 q140 (@RankCircuits.Cash.Proof.aj ℝ q17 q141 q143)
   have q145 := RankCircuits.Cash.Proof.preR q6 _ _ _ 400 (@RankCircuits.Cash.Proof.epsR ℝ q17 q56)
   have q146 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q145 rfl
   have q147 := RankCircuits.Cash.Proof.preR q6 _ _ _ 400 (@RankCircuits.Cash.Proof.epsR ℝ q17 q54)
   have q148 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q147 rfl
   let q149 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 400 q56)
   let q150 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q6 400 q54)
   have q151 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q146 q148 (@RankCircuits.Cash.Proof.aj ℝ q17 q149 q150)
   let q152 := RankCircuits.Cash.Proof.node q141 q143
   let q153 := RankCircuits.Cash.Proof.node q149 q150
   have q154 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q144 q151 (@RankCircuits.Cash.Proof.aj ℝ q17 q152 q153)
   have q156 := @RankCircuits.Cash.Proof.epsL ℝ q17 RankCircuits.Cash.Proof.eps
   have q157 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 1 1 q156) rfl
   have q158 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q6 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q6)) q157
   have q159 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 2 1 q156) rfl
   have q160 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q158 (@RankCircuits.Cash.Proof.normAtom ℝ q17 q6) q159
   have q161 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 3 3 q156) rfl
   have q162 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q160 q161
   have q163 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 6 6 q156) rfl
   have q164 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q162 q163
   have q165 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 12 12 q156) rfl
   have q166 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q164 q165
   have q167 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 24 1 q156) rfl
   have q168 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q166 (@RankCircuits.Cash.Proof.normAtom ℝ q17 q6) q167
   have q169 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 25 25 q156) rfl
   have q170 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q168 q169
   have q171 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 50 50 q156) rfl
   have q172 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q170 q171
   have q173 := RankCircuits.Cash.Proof.preB q6 _ _ _ 100 100 q156
   have q174 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q173 rfl
   have q175 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q172 q174
   have q176 := RankCircuits.Cash.Proof.preB q6 _ _ _ 200 200 q156
   have q177 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q176 rfl
   have q178 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q175 q177
   have q179 := RankCircuits.Cash.Proof.preL q6 _ _ _ 400 (@RankCircuits.Cash.Proof.epsL ℝ q17 q116)
   have q180 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q179 rfl
   let q181 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q142
   have q182 := @RankCircuits.Cash.Proof.ajs ℝ q17 q181 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q183 := Grains.Proof.invert _ _ _ _ _ q178 (@RankCircuits.Cash.Proof.normAtom ℝ q17 (q7⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q112 rfl) q180 q182
   have q184 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q156 rfl
   have q185 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q17 q142) (@Eq.refl Bool true)
   have q186 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q181
   have q187 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q181 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q181 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q181) q184 q185 q186
   have q188 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q142 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q189 := @RankCircuits.Cash.Proof.left1 ℝ _ q141 q143 q181 RankCircuits.Cash.Proof.z q141 q188 (@RankCircuits.Cash.Proof.azr ℝ q17 q141)
   have q190 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q141
   let q191 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q141
   have q192 := @RankCircuits.Cash.Proof.right1 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q181 q152 q141 q191 q189 q190
   have q193 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q192 (@RankCircuits.Cash.Proof.aj ℝ q17 q191 q153)
   let q195 := RankCircuits.Cash.Proof.pre q6 500 RankCircuits.Cash.Proof.eps
   have q196 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q17 q195) rfl
   have q197 := RankCircuits.Cash.Proof.preB q6 _ _ _ 400 500 (@RankCircuits.Cash.Proof.epsR ℝ q17 q130)
   have q198 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q197 rfl
   let q199 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q195
   let q200 := RankCircuits.Cash.Proof.pre q6 900 q130
   let q201 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q200
   have q202 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q196 q198 (@RankCircuits.Cash.Proof.aj ℝ q17 q199 q201)
   have q203 := RankCircuits.Cash.Proof.preB q6 _ _ _ 400 500 (@RankCircuits.Cash.Proof.epsR ℝ q17 q56)
   have q204 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q203 rfl
   have q205 := RankCircuits.Cash.Proof.preB q6 _ _ _ 400 500 (@RankCircuits.Cash.Proof.epsR ℝ q17 q54)
   have q206 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q205 rfl
   let q207 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 900 q56)
   let q208 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q6 900 q54)
   have q209 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q204 q206 (@RankCircuits.Cash.Proof.aj ℝ q17 q207 q208)
   let q210 := RankCircuits.Cash.Proof.node q207 q208
   have q211 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.node q199 q201) q210
   have q212 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q202 q209 q211
   let q214 := q6 ^ 500
   let q215 := RankCircuits.Cash.Proof.pre q214⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q216 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q17 q215) (@Eq.refl Bool true)
   have q217 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q17) (@RankCircuits.Cash.Proof.normAtom ℝ q17 (q214⁻¹)) q216
   have q218 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q17 1 q214) q217
   have q219 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q130 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q220 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q130
   have q221 := @RankCircuits.Cash.Proof.normNeg ℝ _ q4 q131 q220 (@RankCircuits.Cash.Proof.normAtom ℝ q17 q4) q219
   let q222 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q215
   have q223 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q218 q221 (@RankCircuits.Cash.Proof.aj ℝ q17 q222 q220)
   have q224 := Ready.slot_err (Near.ready n) _ (Cabinet.Small.fits small i)
   have q225 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q223 q224
   have q226 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q215 RankCircuits.Cash.Proof.eps q215 500 (@RankCircuits.Cash.Proof.epsR ℝ q17 q215)
   have q227 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q226 (@Eq.refl Bool true)
   have q228 := RankCircuits.Cash.Proof.preR q6 _ _ _ 500 (@RankCircuits.Cash.Proof.epsR ℝ q17 q130)
   have q229 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q228 rfl
   let q230 := RankCircuits.Cash.Proof.pre q6 500 q215
   let q231 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q230
   have q232 := @RankCircuits.Cash.Proof.ajs ℝ q17 q231 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q6 500 q130))
   have q233 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q227 q229 q232
   have q234 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q225 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q16 rfl) q233
   have q235 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 7 7 q156) rfl
   have q236 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 6 1 q156) rfl
   have q237 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q162 (@RankCircuits.Cash.Proof.normAtom ℝ q17 q6) q236
   have q238 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q237 q235
   have q239 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 14 1 q156) rfl
   have q240 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q238 (@RankCircuits.Cash.Proof.normAtom ℝ q17 q6) q239
   have q241 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 15 15 q156) rfl
   have q242 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q240 q241
   have q243 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 30 1 q156) rfl
   have q244 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q242 (@RankCircuits.Cash.Proof.normAtom ℝ q17 q6) q243
   have q245 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 31 31 q156) rfl
   have q246 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q244 q245
   have q247 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 62 62 q156) rfl
   have q248 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q246 q247
   have q249 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 124 1 q156) rfl
   have q250 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q248 (@RankCircuits.Cash.Proof.normAtom ℝ q17 q6) q249
   have q251 := RankCircuits.Cash.Proof.preB q6 _ _ _ 125 125 q156
   have q252 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q251 rfl
   have q253 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q250 q252
   have q254 := RankCircuits.Cash.Proof.preB q6 _ _ _ 250 250 q156
   have q255 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q254 rfl
   have q256 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q253 q255
   have q257 := RankCircuits.Cash.Proof.preL q6 _ _ _ 500 (@RankCircuits.Cash.Proof.epsL ℝ q17 q215)
   have q258 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q257 rfl
   have q259 := @RankCircuits.Cash.Proof.ajs ℝ q17 q231 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q260 := Grains.Proof.invert q214 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q195) q222 q231 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q231) q256
     (@RankCircuits.Cash.Proof.normAtom ℝ q17 (q214⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q16 rfl) q258 q259
   have q261 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q156 rfl
   have q262 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q17 q230) (@Eq.refl Bool true)
   have q263 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q230)
   have q264 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q261 q262 q263
   have q265 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q234 (RankCircuits.Cash.Proof.heqMul _ _ _ q260 q264) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ q231 _ _ _
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q230 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q266 := RankCircuits.Cash.Proof.pre q6 400 RankCircuits.Cash.Proof.eps
   have q267 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q17 q266) rfl
   have q268 := RankCircuits.Cash.Proof.preB q6 _ _ _ 500 400 (@RankCircuits.Cash.Proof.epsR ℝ q17 q130)
   have q269 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q268 rfl
   let q270 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q266
   have q271 := @RankCircuits.Cash.Proof.aj ℝ q17 q270 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q200)
   have q272 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q267 q269 q271
   have q273 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q265 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q112 rfl) q272
   have q275 := @RankCircuits.Cash.Proof.preB ℝ _ q6 RankCircuits.Cash.Proof.eps q56 q56 400 500 (@RankCircuits.Cash.Proof.epsL ℝ q17 q56)
   have q276 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q275 (@Eq.refl Bool true)
   have q277 := @RankCircuits.Cash.Proof.preB ℝ _ q6 RankCircuits.Cash.Proof.eps q54 q54 400 500 (@RankCircuits.Cash.Proof.epsL ℝ q17 q54)
   have q278 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q277 (@Eq.refl Bool true)
   have q279 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q276 q278 (@RankCircuits.Cash.Proof.aj ℝ q17 q207 q208)
   have q280 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q17 q266) rfl
   have q281 := RankCircuits.Cash.Proof.preB q6 _ _ _ 400 100 q156
   have q282 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q281 rfl
   have q283 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q280 q282 (@RankCircuits.Cash.Proof.aj ℝ q17 q270 q199)
   have q284 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.node q270 q199) q210
   have q285 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q283 q279 q284
   let q287 := RankCircuits.Cash.Proof.pre q6 100 RankCircuits.Cash.Proof.eps
   let q288 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q287
   let q289 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q288
   let q290 := RankCircuits.Cash.Proof.node q289 q93
   have q291 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q17 q93 q289) (@RankCircuits.Cash.Proof.aj ℝ q17 q290 q94)
   have q292 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q107 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q293 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q100 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q294 := @RankCircuits.Cash.Proof.left0 ℝ _ q101 q103 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q100) RankCircuits.Cash.Proof.z q103 q293 (@RankCircuits.Cash.Proof.azl ℝ q17 q103)
   have q295 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q292 q294 (@RankCircuits.Cash.Proof.azl ℝ q17 q103)
   have q296 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.node q290 q94) q103
   have q297 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q291 q295 q296
   have q299 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q300 := @RankCircuits.Cash.Proof.both ℝ _ q37 q38 q31 q32 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q299 q28 q36
   let q301 := RankCircuits.Cash.Proof.node q31 q32
   have q302 := @RankCircuits.Cash.Proof.normNeg ℝ _ q47 q44 q301 (RankCircuits.Cash.Proof.normNeg _ _ _ q33 q39) q300
   have q303 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q17 q41) q302 (@RankCircuits.Cash.Proof.aj ℝ q17 q43 q301)
   have q304 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q303 (And.left (And.right q48))
   have q305 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q306 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q17 (|r i|)) q305
   let q307 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q22
   have q308 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q307
   have q309 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q17) q306 q308
   have q310 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q309 (h i)
   have q311 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q17 q42) (@Eq.refl Bool true)
   have q312 := RankCircuits.Cash.Proof.preL q41 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q17 q22)
   have q313 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q312 (@Eq.refl Bool true)
   let q314 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q75
   have q315 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q311 q313 (@RankCircuits.Cash.Proof.aj ℝ q17 q43 q314)
   have q316 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q17 q30) (@Eq.refl Bool true)
   have q317 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q17 q27) (@Eq.refl Bool true)
   have q318 := @RankCircuits.Cash.Proof.mulL ℝ _ q37 q38 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q37 q38 q44 q316 q317 (@RankCircuits.Cash.Proof.aj ℝ q17 q37 q38)
   have q319 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q17 q22)
   have q320 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q319 rfl
   have q321 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q17 q22)
   have q322 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q321 (@Eq.refl Bool true)
   let q323 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q68
   let q324 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q70
   have q325 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q320 q322 (@RankCircuits.Cash.Proof.aj ℝ q17 q323 q324)
   have q326 := @RankCircuits.Cash.Proof.ajs ℝ q17 q44 (RankCircuits.Cash.Proof.node q323 q324)
   have q327 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q318 q325 q326
   have q328 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q315 q327 (@RankCircuits.Cash.Proof.both ℝ _ q43 q314 _ q44 _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ q323 q324 q43 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q43 q323)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q324)) (@RankCircuits.Cash.Proof.right1 ℝ _ q37 q38 q314 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q314 q38) (@RankCircuits.Cash.Proof.aj ℝ _ q37 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q329 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q49 q310 q328
   have q330 := @RankCircuits.Cash.Proof.aLeaf ℝ q17 q42 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q331 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q42
   have q332 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q330 (@RankCircuits.Cash.Proof.aj ℝ q17 q323 q331)
   let q333 := RankCircuits.Cash.Proof.node q323 q331
   have q334 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q332 (@RankCircuits.Cash.Proof.aj ℝ q17 q333 q324)
   have q335 := @RankCircuits.Cash.Proof.right1 ℝ _ q314 q38 q32 RankCircuits.Cash.Proof.z q314 q35 (@RankCircuits.Cash.Proof.azr ℝ q17 q314)
   have q336 := @RankCircuits.Cash.Proof.both ℝ _ q31 q32 q37 (RankCircuits.Cash.Proof.node q314 q38) RankCircuits.Cash.Proof.z q314 q314 q34 q335 (@RankCircuits.Cash.Proof.azl ℝ q17 q314)
   have q337 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.node q333 q324) q314
   have q338 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q334 q336 q337
   have q339 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q304 q329 q338
   have q340 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q81 rfl
   have q341 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q90 rfl
   have q342 := RankCircuits.Cash.Proof.preR q6 _ _ _ 500 (@RankCircuits.Cash.Proof.epsR ℝ q17 q42)
   have q343 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q342 rfl
   let q344 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q92
   let q345 := RankCircuits.Cash.Proof.pre q6 500 q42
   let q346 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q345
   have q347 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q341 q343 (@RankCircuits.Cash.Proof.aj ℝ q17 q344 q346)
   let q348 := RankCircuits.Cash.Proof.node q344 q346
   let q349 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q85
   have q350 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q347 q340 (@RankCircuits.Cash.Proof.aj ℝ q17 q348 q349)
   have q351 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q98 rfl
   let q352 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q102
   have q353 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.node q348 q349) q352
   have q354 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q350 q351 q353
   have q355 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q339 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q16 rfl) q354
   have q356 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q85 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q357 := @RankCircuits.Cash.Proof.left0 ℝ _ q86 q88 q349 RankCircuits.Cash.Proof.z q88 q356 (@RankCircuits.Cash.Proof.azl ℝ q17 q88)
   have q358 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q92 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q359 := @RankCircuits.Cash.Proof.right0 ℝ _ q344 q346 q93 RankCircuits.Cash.Proof.z q346 q358 (@RankCircuits.Cash.Proof.azl ℝ q17 q346)
   let q360 := RankCircuits.Cash.Proof.node q289 q346
   have q361 := @RankCircuits.Cash.Proof.left1 ℝ _ q289 q93 q348 q346 q360 q359 (@RankCircuits.Cash.Proof.aj ℝ q17 q289 q346)
   have q362 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q361 q357 (@RankCircuits.Cash.Proof.aj ℝ q17 q360 q88)
   have q363 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q102 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q364 := RankCircuits.Cash.Proof.node q360 q88
   have q365 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q362 q363 (@RankCircuits.Cash.Proof.azr ℝ q17 q364)
   have q367 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q368 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q17 (|r i|)) (RankCircuits.Cash.Proof.normNeg _ _ _ q21 q367) (@RankCircuits.Cash.Proof.ajs ℝ q17 q23 q114)
   have q369 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q368 (And.left (And.right q18))
   have q370 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q371 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q42
   have q372 := @RankCircuits.Cash.Proof.normNeg ℝ _ q41 q43 q371 (@RankCircuits.Cash.Proof.normAtom ℝ q17 q41) q370
   have q373 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q218 q372 (@RankCircuits.Cash.Proof.ajs ℝ q17 q222 q371)
   have q374 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q373 (rate_err e n _ (Cabinet.Small.fits small i))
   have q375 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q342 rfl
   let q376 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q345
   have q377 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q375 q227 (@RankCircuits.Cash.Proof.aj ℝ q17 q376 q231)
   have q378 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q374 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q16 rfl) q377
   have q379 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q378 (RankCircuits.Cash.Proof.heqMul _ _ _ q260 q264) (@RankCircuits.Cash.Proof.both ℝ _ q376 q231 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q376 _)
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q230 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
   have q380 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q17 q19) rfl
   have q381 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q6 _ _ _ 500 q59) rfl
   let q382 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q87
   have q383 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q380 q381 (@RankCircuits.Cash.Proof.aj ℝ q17 q24 q382)
   have q384 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q17 q22) rfl
   have q385 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q6 _ _ _ 500 q73) rfl
   let q386 := RankCircuits.Cash.Proof.node q23 q352
   have q387 := @RankCircuits.Cash.Proof.mulR ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q376 q23 q23 q352 q386 q384 q385 (@RankCircuits.Cash.Proof.aj ℝ q17 q23 q352)
   have q388 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.node q24 q382) q386
   have q389 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q383 q387 q388
   have q390 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q26 q379 q389
   have q391 := @RankCircuits.Cash.Proof.right0 ℝ _ q24 q382 q114 RankCircuits.Cash.Proof.z q382 q20 (@RankCircuits.Cash.Proof.azl ℝ q17 q382)
   have q392 := @RankCircuits.Cash.Proof.aLeaf ℝ q17 q22 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q393 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q22
   let q394 := RankCircuits.Cash.Proof.node q393 q352
   have q395 := @RankCircuits.Cash.Proof.right0 ℝ _ q23 q352 q23 q393 q394 q392 (@RankCircuits.Cash.Proof.aj ℝ q17 q393 q352)
   have q396 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q391 q395 (@RankCircuits.Cash.Proof.aj ℝ q17 q382 q394)
   have q397 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q369 q390 q396
   have q398 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q156 rfl
   have q399 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q17 q345) (@Eq.refl Bool true)
   have q400 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q376
   let q401 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q376
   have q402 := @RankCircuits.Cash.Proof.mulR ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q376 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q376 q401 q398 q399 q400
   have q403 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q17 q22) rfl
   have q404 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q6 _ _ _ 500 q73) rfl
   let q405 := RankCircuits.Cash.Proof.node q307 q103
   have q406 := @RankCircuits.Cash.Proof.mulR ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q376 q307 q307 q103 q405 q403 q404 (@RankCircuits.Cash.Proof.aj ℝ q17 q307 q103)
   have q407 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q402 q406 (@RankCircuits.Cash.Proof.aj ℝ q17 q401 q405)
   have q408 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q310 q379 q407
   have q409 := Grains.Proof.pos (⟨2, 0, 0⟩) _ Grains.Proof.eps_pos rfl
   have q410 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q156 rfl
   have q411 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q17 q345) (@Eq.refl Bool true)
   let q412 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q345
   have q413 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q412
   have q414 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q410 q411 q413
   have q415 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q17 q22) rfl
   have q416 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q17 q102) (@Eq.refl Bool true)
   let q417 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q22
   let q418 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q102
   have q419 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q415 q416 (@RankCircuits.Cash.Proof.aj ℝ q17 q417 q418)
   let q420 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q412
   have q421 := @RankCircuits.Cash.Proof.aj ℝ q17 q420 (RankCircuits.Cash.Proof.node q417 q418)
   have q422 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q414 q419 q421
   have q423 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q408 q409 q422
   have q424 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q22 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q425 := @RankCircuits.Cash.Proof.aLeaf ℝ q17 q102 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
   have q426 := @RankCircuits.Cash.Proof.both ℝ _ q393 q352 q417 q418 RankCircuits.Cash.Proof.z q103 q103 q424 q425 (@RankCircuits.Cash.Proof.azl ℝ q17 q103)
   let q427 := RankCircuits.Cash.Proof.node q420 q382
   have q428 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q17 q382 q420) q426 (@RankCircuits.Cash.Proof.aj ℝ q17 q427 q103)
   have q429 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q397 q423 q428
   have q430 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q87 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q431 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q345 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q432 := @RankCircuits.Cash.Proof.aLeaf ℝ q17 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨3, 0, 0⟩) rfl
   have q433 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps) q288
   let q434 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps) q288
   have q435 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q288 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
     ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps) q434 q432 q433
   have q436 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q435 q431 (@RankCircuits.Cash.Proof.azr ℝ q17 q434)
   have q437 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q436 q430 (@RankCircuits.Cash.Proof.azr ℝ q17 q434)
   have q438 := @RankCircuits.Cash.Proof.right0 ℝ _ q427 q103 q364 q434 (RankCircuits.Cash.Proof.node q434 q103) q437 (@RankCircuits.Cash.Proof.aj ℝ q17 q434 q103)
   have q440 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨2, 0, 0⟩) (⟨6, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q17 q195) rfl
   have q441 := RankCircuits.Cash.Proof.preB q6 _ _ _ 100 500 q156
   have q442 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q441 rfl
   have q443 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q440 q442 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q444 := RankCircuits.Cash.Proof.preB q6 _ _ _ 500 500 (@RankCircuits.Cash.Proof.epsR ℝ q17 q75)
   have q445 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q444 rfl
   let q446 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre q6 600 RankCircuits.Cash.Proof.eps)
   let q447 := RankCircuits.Cash.Proof.pre q6 1000 q75
   have q448 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.node q446 (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ q195)) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q447)
   have q449 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q443 q445 q448
   have q451 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q17 q30) rfl
   have q452 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q17 q27) rfl
   have q453 := @RankCircuits.Cash.Proof.mulL ℝ _ q31 q32 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q31 q32 q301 q451 q452 (@RankCircuits.Cash.Proof.aj ℝ q17 q31 q32)
   have q454 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q319 rfl
   have q455 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q321 rfl
   have q456 := @RankCircuits.Cash.Proof.mulL ℝ _ q31 q32 q307 q69 q71 q76 q454 q455 (@RankCircuits.Cash.Proof.aj ℝ q17 q69 q71)
   have q457 := @RankCircuits.Cash.Proof.mulR ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q307 q301 q301 q76 (RankCircuits.Cash.Proof.node q76 q301) q453 q456 (@RankCircuits.Cash.Proof.ajs ℝ q17 q301 q76)
   let q458 := RankCircuits.Cash.Proof.node q69 q43
   have q459 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q17 q43 q69) (@RankCircuits.Cash.Proof.aj ℝ q17 q458 q71)
   let q460 := RankCircuits.Cash.Proof.node q314 q32
   have q461 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q17 q314 q32) (@RankCircuits.Cash.Proof.aj ℝ q17 q31 q460)
   have q462 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.node q458 q71) (RankCircuits.Cash.Proof.node q31 q460)
   have q463 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q459 q461 q462
   have q464 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q315 q457 q463
   have q465 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q304 q310 q464
   have q466 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q35 (@RankCircuits.Cash.Proof.azr ℝ q17 q314)
   have q467 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q34 q466 (@RankCircuits.Cash.Proof.azl ℝ q17 q314)
   let q468 := RankCircuits.Cash.Proof.node q69 q331
   have q469 := @RankCircuits.Cash.Proof.left1 ℝ _ q69 q43 q43 q331 q468 q330 (@RankCircuits.Cash.Proof.aj ℝ q17 q69 q331)
   have q470 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q469 (@RankCircuits.Cash.Proof.aj ℝ q17 q468 q71)
   have q471 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.node q468 q71) q314
   have q472 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q470 q467 q471
   have q473 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q465 q49 q472
   have q474 := @RankCircuits.Cash.Proof.aLeaf ℝ q17 q75 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   have q475 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q476 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q68 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q477 := @RankCircuits.Cash.Proof.aLeaf ℝ q17 q42 (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
   let q478 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q42
   have q479 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q476 q477 (@RankCircuits.Cash.Proof.azl ℝ q17 q478)
   have q480 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q479 q475 (@RankCircuits.Cash.Proof.azr ℝ q17 q478)
   have q481 := @RankCircuits.Cash.Proof.aj ℝ q17 q478 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q75)
   have q482 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q480 q474 q481
   have q483 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q473 q339 q482
   have q484 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q342 rfl
   have q485 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q98 rfl
   let q486 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q345
   let q487 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q102
   have q488 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q484 q485 (@RankCircuits.Cash.Proof.aj ℝ q17 q486 q487)
   have q489 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q483 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q16 rfl) q488
   have q490 := Grains.Proof.pos (⟨4, 0, 0⟩) _ Grains.Proof.eps_pos rfl
   have q491 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) q156 rfl
   have q492 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q17 q345) rfl
   let q493 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q345
   have q494 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ RankCircuits.Cash.Proof.eps) q493
   have q495 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q491 q492 q494
   have q496 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q379 q490 q495
   have q497 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q345 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q498 := @RankCircuits.Cash.Proof.azr ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q499 := @RankCircuits.Cash.Proof.right1 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ RankCircuits.Cash.Proof.eps) q493 q486 RankCircuits.Cash.Proof.z (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ RankCircuits.Cash.Proof.eps) q497 q498
   have q500 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ RankCircuits.Cash.Proof.eps) q487
   have q501 := @RankCircuits.Cash.Proof.left0 ℝ _ q486 q487 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ RankCircuits.Cash.Proof.eps) q493) (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ RankCircuits.Cash.Proof.eps) q487) q499 q500
   have q502 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q489 q496 q501
   have q503 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q17 q195) rfl
   have q504 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q444 rfl
   have q505 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q195) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q447)
   have q506 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q503 q504 q505
   have q507 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q502 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q16 rfl) q506
   have q508 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q447 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q509 := @RankCircuits.Cash.Proof.aLeaf ℝ q17 q195 (⟨6, 0, 0⟩) (⟨4, 0, 0⟩) (⟨10, 0, 0⟩) rfl
   let q510 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q195
   have q511 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q509 (@RankCircuits.Cash.Proof.aj ℝ q17 q446 q510)
   have q512 := @RankCircuits.Cash.Proof.azr ℝ q17 (RankCircuits.Cash.Proof.node q446 q510)
   have q513 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q511 q508 q512
   have q515 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q17 q195) rfl
   have q516 := RankCircuits.Cash.Proof.preB q6 _ _ _ 500 100 q156
   have q517 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q516 rfl
   have q518 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q515 q517 (@RankCircuits.Cash.Proof.ajs ℝ q17 q510 q446)
   have q520 := Grains.Proof.step _ _ _ q14 (@Grains.Proof.head _ q6 1000000 _ (@Grains.Proof.tail _ _ 64 _ q13)) 0 100 _ 100 _ _ (Grains.Proof.nil q6) rfl
   have q521 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q11 q12) (Grains.Proof.head _ _ _ _ q13) 0 0 _ 100000000 RankCircuits.Cash.Proof.eps q287 q520 rfl
   have q522 := Grains.Proof.step _ _ _ q11 q12 0 0 _ 6400000000 RankCircuits.Cash.Proof.eps q287 q521 rfl
   have q523 := Grains.Proof.step _ _ _ q10 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 204800000000 RankCircuits.Cash.Proof.eps q287 q522 rfl
   have q524 := Grains.Proof.step _ _ _ q9 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 6553600000000 RankCircuits.Cash.Proof.eps q287 q523 rfl
   have q525 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q8 0 0 _ 6553600000000 RankCircuits.Cash.Proof.eps q287 q524 rfl
   have q526 := Grains.Proof.repay 1000000 6553600000000 13 RankCircuits.Cash.Proof.eps q287 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
     ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q287)) (Grains.Proof.b_one 1000000 rfl) q525 rfl
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q527 := @RankCircuits.Cash.Proof.hpos ℝ q17 (⟨1, 0, 99999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q528 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 99999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 10, 0⟩) q156 rfl
   have q529 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 99999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 99999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (@RankCircuits.Cash.Proof.epsR ℝ q17 q287) rfl
   have q530 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 99999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q287)
   have q531 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q528 q529 q530
   have q532 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q526 q527 q531
   have q533 := Grains.Proof.pre_pos _ 100 _ q15 Grains.Proof.eps_pos
   have q534 := Grains.Proof.pos (⟨199999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 99999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q533 rfl
   have q535 := @RankCircuits.Cash.Proof.aLeaf ℝ q17 q287 (⟨1, 0, 99999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨199999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 99999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨2, 0, 0⟩) rfl
   have q536 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q287)
   have q537 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q535 q536
   have q538 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q532 q534 q537
   have q540 := fun (q1 : ¬r i * q3 + q4 ≤ r i * q5 + 1 / q7) => have q136 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q135 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
     have q155 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q136 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q112 rfl) q154 :); have q194 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q155
     (RankCircuits.Cash.Proof.heqMul _ _ _ q183 q187) q193 :); have q213 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q194 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q16 rfl) q212 :);
     have q274 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q213 q273 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q210 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ q199 q201 q270 _ _ _ _
     (@RankCircuits.Cash.Proof.ajs ℝ _ q199 q270) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q200 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q210)) :);
     have q286 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q112 rfl) q274 q285 :); have q298 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q111 q286 q297 :);
     have q366 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q298 q355 q365 :);
     have q439 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q366 q429 q438 :); have q450 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q439
     (Grains.Proof.pos (⟨2, 0, 0⟩) _ q16 rfl) q449 :); have q514 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q450 q507 q513 :);
     have q519 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q16 rfl) q514 q518 :); have q539 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q519 q538
     (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q287 _ _ (@Eq.refl Bool true)) q36) :); (RankCircuits.Cash.Proof.hfalse q539 :)
   exact Classical.byContradiction q540)

end Aligned
end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
