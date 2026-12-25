-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.Execute.Piece
public import OAI.NumberTheory.EllipticRank.Inv.Execute.Hold
public import OAI.NumberTheory.EllipticRank.Inv.Route.Deficit

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

theorem Wallet.Sound.delta_le {w : P.Wallet} (hw : Sound E w)
    {α} (a b : Bundle P.W α) (h : w.Has (a.slots.prod b.slots)) :
    w.delta a b ≤ wr a + wr b + 12 * (we a + we b) := by
  have e : w.q.diff a b ≤ wr (a.prod b) + we (a.prod b) :=
    hw.ent_upper (a.prod b).ctx (by rwa [Bundle.slots_ctx,Bundle.slots_prod]) _
  rw [wr_prod,we_prod] at e
  unfold delta; (set_option backward.isDefEq.respectTransparency false in
                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 10)
                 have q5 := fun (q1 : ¬2 * Db.diff w.q a b - wr a - wr b + 10 * (we a + we b) ≤ wr a + wr b + 12 * (we a + we b)) =>
                   have q3 : ((wr a + wr b + 12 * (we a + we b)) : ℝ) < (2 * Db.diff w.q a b - wr a - wr b + 10 * (we a + we b)) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination e + (1 / 2) * q3 : (0 : ℝ) < 0) :)
                 exact Classical.byContradiction q5)

namespace Seal
variable (s : Seal W B)

set_option maxHeartbeats 4000000 in
/-- Stock one token: use primitive or zero supply.
For seed with primitive credit, discrepancy with itself small by diagonal absorption.
For volume credit, use free zero-rate supply and crude discrepancy bound. -/
theorem one {t} (h : B.Visible t) :
    ∃ a : Bundle P.W t.shape, a.l.All Port.Native ∧ a.slots.size = 1 ∧
      we a ≤ 1 / (P.s.T : ℝ)^500 ∧
      a.slots.total toll + P.s.L * s.base.w.delta a (s.port t) ≤
        P.credit t + t.shape.vol / (P.s.G : ℝ)^57 + 1 / (P.s.T : ℝ)^300 := by
  have err : we (s.port t) ≤ 1 / (P.s.T : ℝ)^500 :=
    (s.we_port _).trans_le (s.near_base.ready.err h)
  have v := t.shape.vol_nonneg
  rcases credit_cases t with c|⟨k,rfl,c⟩
  · obtain ⟨k,⟨e⟩,r,z⟩ := P.zero t.shape h.good.vol
    let a := (Bundle.single P.W (P.supplier k)).turn e
    have native : a.l.All Port.Native := fun _ => ⟨_,rfl⟩
    have err' : we a ≤ 1 / (P.s.T : ℝ)^500 := by
      rw [we_turn,we_single]; change P.s.dust ≤ _; (set_option backward.isDefEq.respectTransparency false in
                                                    let q2 : ℝ := Nat.cast (Scale.T P.s)
                                                    let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                    have q4 := @RankCircuits.Cash.Proof.normAtom ℝ q3 ((Scale.H P.s)⁻¹)
                                                    have q5 := @RankCircuits.Cash.Rules.div_rule ℝ q3 1 (q2 ^ 500 :)
                                                    have q6 := @RankCircuits.Cash.Proof.normAtom ℝ q3 ((q2 ^ 500)⁻¹ :)
                                                    have q7 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (q2 ^ 500)⁻¹ 1 RankCircuits.Cash.Proof.eps :)
                                                    have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q7 (@Eq.refl Bool true)
                                                    have q9 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) q6 q8
                                                    have q10 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (q2 ^ 500)⁻¹ 1 RankCircuits.Cash.Proof.eps :) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q11 := RankCircuits.Cash.Proof.normNeg _ _ _ (Eq.trans q5 q9) q10
                                                    have q12 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q4 q11 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                    have q14 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                    have q15 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q14
                                                    have q16 := Grains.Proof.lower _ _ _ q15 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                    have q17 := Grains.Proof.lower _ _ _ q16 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                    have q18 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                    have q19 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                    have q20 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q17 q18) (Grains.Proof.head _ _ _ _ q19)
                                                    have q21 := Grains.Proof.lower _ _ _ q20 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q19))
                                                    have q22 := Grains.Proof.lower _ _ _ q21 (@Grains.Proof.head q2 _ 1000000 _ (@Grains.Proof.tail _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q19)))
                                                    have q23 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail q2 _ 1000000 _ (@Grains.Proof.tail _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q19)))
                                                    have q24 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail q2 _ 1000000 _ (@Grains.Proof.tail _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q19)))
                                                    have q25 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q22 q23) (Grains.Proof.head _ _ _ _ q24)
                                                    have q26 := Grains.Proof.pre_pos _ 1 _ q25 Grains.Proof.eps_pos
                                                    have q27 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (q2 ^ 500)⁻¹ 1 RankCircuits.Cash.Proof.eps :)
                                                    have q28 := RankCircuits.Cash.Proof.preR (Scale.H P.s) _ _ _ 1 q27
                                                    have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q28 (@Eq.refl Bool true)
                                                    have q30 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (Scale.H P.s)⁻¹ 1 RankCircuits.Cash.Proof.eps)
                                                    have q31 := RankCircuits.Cash.Proof.preR (Scale.H P.s) _ _ _ 1 q30
                                                    have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
                                                    have q33 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Scale.H P.s) 1 (RankCircuits.Cash.Proof.pre
                                                      (q2 ^ 500)⁻¹ 1 RankCircuits.Cash.Proof.eps)) :) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Scale.H P.s) 1 (RankCircuits.Cash.Proof.pre
                                                      (Scale.H P.s)⁻¹ 1 RankCircuits.Cash.Proof.eps)))
                                                    have q34 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q29 q32 q33
                                                    have q36 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Scale.H P.s)
                                                    have q37 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (Scale.H P.s)⁻¹ 1 RankCircuits.Cash.Proof.eps)
                                                    have q38 := RankCircuits.Cash.Proof.preL (Scale.H P.s) _ _ _ 1 q37
                                                    have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 rfl
                                                    have q40 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Scale.H P.s) 1 (RankCircuits.Cash.Proof.pre
                                                      (Scale.H P.s)⁻¹ 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                    have q41 := Grains.Proof.invert _ _ _ _ _ q36 q4 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q26 rfl) q39 q40
                                                    have q42 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                                                    have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q42 rfl
                                                    have q44 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (Scale.H P.s) 1 (RankCircuits.Cash.Proof.pre (Scale.H P.s)⁻¹ 1 RankCircuits.Cash.Proof.eps))
                                                    have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q44 (@Eq.refl Bool true)
                                                    have q46 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
                                                      (Scale.H P.s) 1 (RankCircuits.Cash.Proof.pre (Scale.H P.s)⁻¹ 1 RankCircuits.Cash.Proof.eps)))
                                                    have q47 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q43 q45 q46
                                                    have q49 := Grains.Proof.pre_pos _ 500 _ q21 Grains.Proof.eps_pos
                                                    let q50 := RankCircuits.Cash.Proof.pre q2 500 RankCircuits.Cash.Proof.eps
                                                    have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q3 q50) rfl
                                                    have q52 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (Scale.H P.s) 1 (RankCircuits.Cash.Proof.pre (q2 ^ 500)⁻¹ 1 RankCircuits.Cash.Proof.eps) :)
                                                    have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 500 q52) (@Eq.refl Bool true)
                                                    have q54 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q50) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 500
                                                      (RankCircuits.Cash.Proof.pre (Scale.H P.s) 1 (RankCircuits.Cash.Proof.pre (q2 ^ 500)⁻¹ 1 RankCircuits.Cash.Proof.eps))) :)
                                                    have q55 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q51 q53 q54
                                                    have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 1 q42) rfl
                                                    have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q42) rfl
                                                    have q59 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2)) q58
                                                    have q60 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q59 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q57
                                                    have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 3 3 q42) rfl
                                                    have q62 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q60 q61
                                                    have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 6 1 q42) rfl
                                                    have q64 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q62 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q63
                                                    have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 7 7 q42) rfl
                                                    have q66 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q64 q65
                                                    have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 14 1 q42) rfl
                                                    have q68 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q66 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q67
                                                    have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 15 15 q42) rfl
                                                    have q70 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q68 q69
                                                    have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 30 1 q42) rfl
                                                    have q72 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q70 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q71
                                                    have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 31 31 q42) rfl
                                                    have q74 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q72 q73
                                                    have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 62 62 q42) rfl
                                                    have q76 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q74 q75
                                                    have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 124 1 q42) rfl
                                                    have q78 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q76 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q77
                                                    have q79 := RankCircuits.Cash.Proof.preB q2 _ _ _ 125 125 q42
                                                    have q80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q79 rfl
                                                    have q81 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q78 q80
                                                    have q82 := RankCircuits.Cash.Proof.preB q2 _ _ _ 250 250 q42
                                                    have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q82 rfl
                                                    have q84 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q81 q83
                                                    have q85 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q2 _ _ _ 500 q7) rfl
                                                    have q86 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 500 (RankCircuits.Cash.Proof.pre
                                                      (q2 ^ 500)⁻¹ 1 RankCircuits.Cash.Proof.eps)) :) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                    have q87 := Grains.Proof.invert _ _ _ _ _ q84 q6 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q49 rfl) q85 q86
                                                    let q88 := RankCircuits.Cash.Proof.pre (Scale.H P.s) 1 RankCircuits.Cash.Proof.eps
                                                    have q89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q3 q88) rfl
                                                    have q90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q2 _ q88 _ 500 q28) rfl
                                                    have q91 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q88) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 500
                                                      (RankCircuits.Cash.Proof.pre (Scale.H P.s) 1 (RankCircuits.Cash.Proof.pre (q2 ^ 500)⁻¹ 1 RankCircuits.Cash.Proof.eps))) :)
                                                    have q92 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q89 q90 q91
                                                    have q94 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q22 q23) (Grains.Proof.head _ _ _ _ q24) 0 1 _ 1 _ _ (Grains.Proof.nil (Scale.H P.s)) rfl
                                                    have q95 := Grains.Proof.step _ _ _ q22 q23 0 0 _ 1000000 RankCircuits.Cash.Proof.eps q88 q94 rfl
                                                    have q96 := Grains.Proof.step _ _ _ q21 (@Grains.Proof.head q2 _ 1000000 _ (@Grains.Proof.tail _ q2 1000000 _
                                                      (@Grains.Proof.tail _ _ 64 _ q19))) 0 0 _ 1000000000000 RankCircuits.Cash.Proof.eps q88 q95 rfl
                                                    have q97 := Grains.Proof.step _ _ _ q20 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q19)) 500 0 _ 999999999999999500 RankCircuits.Cash.Proof.eps q88 q96 rfl
                                                    have q98 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q17 q18) (Grains.Proof.head _ _ _ _ q19) 0 0 _ 999999999999999500000000 q50 q88 q97 rfl
                                                    have q99 := Grains.Proof.step _ _ _ q17 q18 0 0 _ 63999999999999968000000000 q50 q88 q98 rfl
                                                    have q100 := Grains.Proof.step _ _ _ q16 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                      (Scale.grain P.s))))) 0 0 _ 2047999999999998976000000000 q50 q88 q99 rfl
                                                    have q101 := Grains.Proof.step _ _ _ q15 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                      (Scale.grain P.s)))) 0 0 _ 65535999999999967232000000000 q50 q88 q100 rfl
                                                    have q102 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q14 0 0 _ 65535999999999967232000000000 q50 q88 q101 rfl
                                                    have q103 := Grains.Proof.repay 1000000 65535999999999967232000000000 13 q50 q88 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                      ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q50) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q88)) (Grains.Proof.b_one 1000000 rfl) q102 rfl
                                                      (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                    have q104 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                    have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                      (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q50) rfl
                                                    have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                      (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q88) rfl
                                                    have q107 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q50) (RankCircuits.Cash.Proof.leaf
                                                      ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q88)
                                                    have q108 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q105 q106 q107
                                                    have q109 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q103 q104 q108
                                                    have q110 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q26 rfl
                                                    have q111 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q88 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                      (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                                    have q112 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q50) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q88)
                                                    have q113 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q111 q112
                                                    have q114 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q109 q110 q113
                                                    have q116 := fun (q1 : (¬Scale.dust P.s ≤ 1 / q2 ^ 500 :)) => have q13 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q12
                                                      (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q35 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q13 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q26 rfl) q34 :);
                                                      have q48 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q35 (RankCircuits.Cash.Proof.heqMul _ _ _ q41 q47) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                      (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
                                                      (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q56 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q48 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q49 rfl) q55 :);
                                                      have q93 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q56 (RankCircuits.Cash.Proof.heqMul _ _ _ q87 q92) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
                                                      (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
                                                      (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q115 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q93 q114
                                                      (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q50 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q88 _ _ (@Eq.refl Bool true))
                                                      (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q115 :)
                                                    exact Classical.byContradiction q116)
    refine ⟨a,native,by simp only [a,_root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_eq, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.card_bag, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.port_seed, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.l_wrap, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_stub, _root_.OAI.NumberTheory.EllipticRank.Inv.Coupon.slots_saw, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Stamp.l_one, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_mk, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_pi, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_read, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Fork.l_input, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusI, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Rename.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.l_portfolio, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_turn, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusK, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_diff, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Tape.slots_block, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_copies, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_noop, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_key, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_tap, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_fuse, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_c, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_ofBag, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_aux, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_proj, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_pi],err',?_⟩
    have free : a.slots.total toll = 0 := by simp only [a,_root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_eq, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.card_bag, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.port_seed, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.l_wrap, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_stub, _root_.OAI.NumberTheory.EllipticRank.Inv.Coupon.slots_saw, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Stamp.l_one, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_mk, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_pi, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_read, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Fork.l_input, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusI, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Rename.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.l_portfolio, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_turn, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusK, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_diff, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Tape.slots_block, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_copies, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_noop, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_key, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_tap, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_fuse, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_c, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_ofBag, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_aux, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_proj, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_pi];
                                               exact z
    have rate : wr a = 0 := by rw [wr_turn,wr_single]; exact r
    have d := s.base.sound.delta_le a (s.port t)
      (Wallet.Has.swap (.native (s.near_base.ready.port h) native))
    rw [s.wr_port] at d
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := SlotList.total (Bundle.slots a) toll
     let q3 := P.s.L
     let q4 := delta s.base.w a (port s t)
     let q5 := Shape.vol (Catalog.Tok.shape t)
     let q6 : ℝ := Nat.cast P.s.G
     let q7 := q6 ^ 57
     let q8 : ℝ := Nat.cast (Scale.T P.s)
     let q9 := q8 ^ 300
     have q10 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
     have q11 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q10
     have q12 := Grains.Proof.lower _ _ _ q11 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
     have q13 := Grains.Proof.lower _ _ _ q12 (@Grains.Proof.head _ q3 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q14 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ q3 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q15 := Grains.Proof.pre_pos _ 57 _ (Grains.Proof.lower _ _ _ q13 q14) Grains.Proof.eps_pos
     let q16 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q17 := @RankCircuits.Cash.Proof.certify _ q16 RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q5) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
       (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) v
     have q18 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ q3 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q19 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q13 q14) (Grains.Proof.head _ _ _ _ q18)
     have q20 := Grains.Proof.step _ _ _ q19 (@Grains.Proof.head _ q8 1000000 _ (@Grains.Proof.tail q6 _ 64 _ q18)) 500 500 _ 0 _ _ (Grains.Proof.nil q8) rfl
     let q21 := RankCircuits.Cash.Proof.pre q8 500 RankCircuits.Cash.Proof.eps
     have q22 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q13 q14) (Grains.Proof.head _ _ _ _ q18) 0 0 _ 0 q21 q21 q20 rfl
     have q23 := Grains.Proof.step _ _ _ q13 q14 57 60 _ 3 q21 q21 q22 rfl
     let q24 := RankCircuits.Cash.Proof.pre q6 57 q21
     let q25 := RankCircuits.Cash.Proof.pre q6 60 q21
     have q26 := Grains.Proof.step _ _ _ q12 (@Grains.Proof.head _ q3 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 1 0 _ 95 q24 q25 q23 rfl
     let q27 := RankCircuits.Cash.Proof.pre q3 1 q24
     have q28 := Grains.Proof.step _ _ _ q11 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 3040 q27 q25 q26 rfl
     have q29 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q10 0 0 _ 3040 q27 q25 q28 rfl
     let q30 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q25
     have q31 := Grains.Proof.repay 1000000 3040 13 q27 q25 (RankCircuits.Cash.Proof.node q30 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q27))
       (Grains.Proof.b_one 1000000 rfl) q29 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q32 := @RankCircuits.Cash.Proof.hpos ℝ q16 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
     have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q16 q25) rfl
     have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q16 q27) rfl
     let q35 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q27
     have q36 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q25) q35
     have q37 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q33 q34 q36
     have q38 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q31 q32 q37
     have q39 := Grains.Proof.lower _ _ _ q19 (@Grains.Proof.head _ q8 1000000 _ (@Grains.Proof.tail q6 _ 64 _ q18))
     have q40 := Grains.Proof.pre_pos _ 500 _ q39 Grains.Proof.eps_pos
     have q41 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q38 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q40 rfl) (@RankCircuits.Cash.Proof.left0 ℝ _ _ q35 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       (@RankCircuits.Cash.Proof.aj ℝ _ _ q35))
     have q42 := Grains.Proof.pre_pos _ 60 _ (Grains.Proof.lower _ _ _ q13 q14) q40
     have q43 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q42 rfl
     have q44 := @RankCircuits.Cash.Proof.aLeaf ℝ q16 q25 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
     let q45 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q21
     have q46 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q44 (@RankCircuits.Cash.Proof.aj ℝ q16 q45 q30)
     have q47 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.node q45 q30) q35
     have q48 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q41 q43 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q46 q47)
     let q49 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
     have q50 := RankCircuits.Cash.Proof.preR q8 _ _ _ 500 (@RankCircuits.Cash.Proof.epsR ℝ q16 q49)
     have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q6 _ _ _ 60 q50) (@Eq.refl Bool true)
     have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q50 rfl
     let q53 := RankCircuits.Cash.Proof.pre q8 500 q49
     let q54 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q53
     let q55 := RankCircuits.Cash.Proof.pre q6 60 q53
     let q56 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q55
     have q57 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q52 q51 (@RankCircuits.Cash.Proof.aj ℝ q16 q54 q56)
     have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q3 q49 q24 _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q6 q49 q21 q53 57 q50)) rfl
     let q59 := RankCircuits.Cash.Proof.pre q3 1 (RankCircuits.Cash.Proof.pre q6 57 q53)
     have q60 := @RankCircuits.Cash.Proof.ajs ℝ q16 (RankCircuits.Cash.Proof.node q54 q56) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q59)
     have q61 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q57 q58 q60
     have q62 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q17 q48 q61
     have q63 := Grains.Proof.pre_pos _ 300 _ q39 Grains.Proof.eps_pos
     let q64 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
     have q65 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q16 q64)
     have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q65 (@Eq.refl Bool true)
     have q67 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q16 q3) (@RankCircuits.Cash.Proof.normAtom ℝ q16 q4) q66
     have q68 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q16 q2) q67 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q69 := @RankCircuits.Cash.Proof.normAtom ℝ q16 (credit P t)
     let q70 := RankCircuits.Cash.Proof.pre q7⁻¹ 1 RankCircuits.Cash.Proof.eps
     have q71 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q16 q70)
     have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q71 (@Eq.refl Bool true)
     have q73 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q16 q5) (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q7⁻¹)) q72
     have q74 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q16 q5 q7) q73
     have q75 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q69 q74 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let q76 := RankCircuits.Cash.Proof.pre q9⁻¹ 1 RankCircuits.Cash.Proof.eps
     have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q16 q76) (@Eq.refl Bool true)
     have q78 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q16) (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q9⁻¹)) q77
     have q79 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q16 1 q9) q78
     have q80 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q75 q79 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     let q81 := RankCircuits.Cash.Proof.pre (credit P t) 1 RankCircuits.Cash.Proof.eps
     have q82 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q81 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q83 := @RankCircuits.Cash.Proof.azl ℝ q16 RankCircuits.Cash.Proof.z
     have q84 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q76 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q85 := RankCircuits.Cash.Proof.pre q5 1 q70
     have q86 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q85 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q87 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q84 q86 q83
     have q88 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q82 q87 q83
     have q89 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q68 (RankCircuits.Cash.Proof.normNeg _ _ _ q80 q88) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
       (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q91 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q64 RankCircuits.Cash.Proof.eps q64 300 (@RankCircuits.Cash.Proof.epsR ℝ q16 q64)
     let q92 := RankCircuits.Cash.Proof.pre q8 300 q64
     have q93 := @RankCircuits.Cash.Proof.preL ℝ _ q3 q64 (RankCircuits.Cash.Proof.pre q8 300 RankCircuits.Cash.Proof.eps) q92 1 q91
     have q94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q93 (@Eq.refl Bool true)
     have q95 := RankCircuits.Cash.Proof.preR q8 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ q16 q81)
     have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q95 rfl
     let q97 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
     have q98 := RankCircuits.Cash.Proof.preR q8 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ q16 q97)
     have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q98 (@Eq.refl Bool true)
     let q100 := RankCircuits.Cash.Proof.pre q8 300 q81
     let q101 := RankCircuits.Cash.Proof.pre q8 300 q97
     have q102 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q100) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q101)
     have q103 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q96 q99 q102
     have q104 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q94 q103 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q105 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q76 RankCircuits.Cash.Proof.eps q76 300 (@RankCircuits.Cash.Proof.epsR ℝ q16 q76)
     have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q105 (@Eq.refl Bool true)
     have q107 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q85 RankCircuits.Cash.Proof.eps q85 300 (@RankCircuits.Cash.Proof.epsR ℝ q16 q85)
     have q108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q107 (@Eq.refl Bool true)
     let q109 := RankCircuits.Cash.Proof.pre q8 300 q76
     let q110 := RankCircuits.Cash.Proof.pre q8 300 q85
     have q111 := @RankCircuits.Cash.Proof.ajs ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q109) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q110)
     have q112 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q106 q108 q111
     have q113 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q104 q112 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q115 := @RankCircuits.Cash.Proof.epsL ℝ q16 RankCircuits.Cash.Proof.eps
     have q116 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 1 1 q115) rfl
     have q117 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q8 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q8)) q116
     have q118 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 2 2 q115) rfl
     have q119 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q117 q118
     have q120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 4 4 q115) rfl
     have q121 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q119 q120
     have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 8 1 q115) rfl
     have q123 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q121 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q8) q122
     have q124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 9 9 q115) rfl
     have q125 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q123 q124
     have q126 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 18 18 q115) rfl
     have q127 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q125 q126
     have q128 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 36 1 q115) rfl
     have q129 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q127 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q8) q128
     have q130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 37 37 q115) rfl
     have q131 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q129 q130
     have q132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 74 1 q115) rfl
     have q133 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q131 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q8) q132
     have q134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 75 75 q115) rfl
     have q135 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q133 q134
     have q136 := RankCircuits.Cash.Proof.preB q8 _ _ _ 150 150 q115
     have q137 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q136 rfl
     have q138 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q135 q137
     have q139 := RankCircuits.Cash.Proof.preL q8 _ _ _ 300 (@RankCircuits.Cash.Proof.epsL ℝ q16 q76)
     have q140 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q139 rfl
     let q141 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q109
     have q142 := @RankCircuits.Cash.Proof.ajs ℝ q16 q141 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q143 := Grains.Proof.invert _ _ _ _ _ q138 (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q9⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q63 rfl) q140 q142
     have q144 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q115 rfl
     have q145 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q16 q109) (@Eq.refl Bool true)
     have q146 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q141
     have q147 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q141 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q141 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q141) q144 q145 q146
     let q149 := RankCircuits.Cash.Proof.pre q6 57 RankCircuits.Cash.Proof.eps
     have q150 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q16 q149) rfl
     have q151 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q92 RankCircuits.Cash.Proof.eps q92 57 (@RankCircuits.Cash.Proof.epsR ℝ q16 q92)
     have q152 := @RankCircuits.Cash.Proof.preL ℝ _ q3 q92 q149 (RankCircuits.Cash.Proof.pre q6 57 q92) 1 q151
     have q153 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q152 (@Eq.refl Bool true)
     have q154 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q150 q153 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q155 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q100 RankCircuits.Cash.Proof.eps q100 57 (@RankCircuits.Cash.Proof.epsR ℝ q16 q100)
     have q156 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q155 (@Eq.refl Bool true)
     have q157 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q101 RankCircuits.Cash.Proof.eps q101 57 (@RankCircuits.Cash.Proof.epsR ℝ q16 q101)
     have q158 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q157 (@Eq.refl Bool true)
     let q159 := RankCircuits.Cash.Proof.pre q6 57 q100
     let q160 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q159
     let q161 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 57 q101)
     have q162 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q156 q158 (@RankCircuits.Cash.Proof.aj ℝ q16 q160 q161)
     have q163 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q154 q162 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q164 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q110 RankCircuits.Cash.Proof.eps q110 57 (@RankCircuits.Cash.Proof.epsR ℝ q16 q110)
     have q165 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q164 (@Eq.refl Bool true)
     let q166 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 (RankCircuits.Cash.Proof.pre q6 57 q92))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q149)
     let q167 := RankCircuits.Cash.Proof.pre q6 57 q110
     have q168 := @RankCircuits.Cash.Proof.ajs ℝ q16 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q160 q161) q166) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q167)
     have q169 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q163 q165 q168
     have q171 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 2 1 q115) rfl
     have q172 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 1 1 q115) rfl
     have q173 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q6 _ (@RankCircuits.Cash.Proof.normAtom ℝ q16 q6)) q172
     have q174 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q173 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q6) q171
     have q175 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 3 3 q115) rfl
     have q176 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q174 q175
     have q177 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 6 1 q115) rfl
     have q178 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q176 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q6) q177
     have q179 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 7 7 q115) rfl
     have q180 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q178 q179
     have q181 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 14 14 q115) rfl
     have q182 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q180 q181
     have q183 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 28 28 q115) rfl
     have q184 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q182 q183
     have q185 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 56 1 q115) rfl
     have q186 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q184 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q6) q185
     have q187 := RankCircuits.Cash.Proof.preL q6 _ _ _ 57 (@RankCircuits.Cash.Proof.epsL ℝ q16 q70)
     have q188 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q187 rfl
     have q189 := @RankCircuits.Cash.Proof.ajs ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 57 q70)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q190 := Grains.Proof.invert _ _ _ _ _ q186 (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q7⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q15 rfl) q188 q189
     have q191 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q70 RankCircuits.Cash.Proof.eps q70 1 (@RankCircuits.Cash.Proof.epsR ℝ q16 q70)
     have q192 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q70 q49 q85 300 q191
     let q193 := RankCircuits.Cash.Proof.pre q8 300 q49
     have q194 := @RankCircuits.Cash.Proof.preL ℝ _ q6 q70 q193 q110 57 q192
     have q195 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q194 rfl
     have q196 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q16 q193) (@Eq.refl Bool true)
     let q197 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q193
     have q198 := @RankCircuits.Cash.Proof.ajs ℝ q16 q197 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q167)
     have q199 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q196 q195 q198
     have q200 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q167 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q201 := RankCircuits.Cash.Proof.node q160 q197
     have q202 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q16 q160 q197) (@RankCircuits.Cash.Proof.aj ℝ q16 q201 q161)
     let q203 := RankCircuits.Cash.Proof.node q201 q161
     have q204 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q202 (@RankCircuits.Cash.Proof.aj ℝ q16 q203 q166)
     have q205 := @RankCircuits.Cash.Proof.azl ℝ q16 (RankCircuits.Cash.Proof.node q203 q166)
     have q206 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q200 q204 q205
     have q208 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q97 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q209 := @RankCircuits.Cash.Proof.normNeg ℝ _ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q97) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q97) (@RankCircuits.Cash.Proof.normAtom ℝ q16 q2) q208
     have q210 := @RankCircuits.Cash.Proof.azl ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q97)
     have q211 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q16) q209 q210
     have q212 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q211 free
     have q213 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q16 q97) rfl
     have q214 := @RankCircuits.Cash.Proof.heqMul ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q97) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q97) q212 q213
     have q215 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q6 _ _ _ 57 q98) rfl
     have q217 := RankCircuits.Cash.Proof.preL q6 _ _ _ 3 (@RankCircuits.Cash.Proof.epsL ℝ q16 q49)
     have q218 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q217 rfl
     have q219 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q174 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q5) q218
     have q220 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q219 (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ q69 q82) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q221 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q220 c
     have q222 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q16 q81) rfl
     let q223 := RankCircuits.Cash.Proof.pre q6 3 q49
     have q224 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q16 q223) (@Eq.refl Bool true)
     have q225 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q81) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q223)
     have q226 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q222 q224 q225
     have q227 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q6 _ _ _ 57 q95) rfl
     have q228 := RankCircuits.Cash.Proof.preR q8 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ q16 q49)
     have q229 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 3 57 q228) rfl
     let q230 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q6 60 q193)
     have q231 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q159) q230
     have q232 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q227 q229 q231
     have q233 := RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q221 q226) q232
     have q234 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q159 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q235 := @RankCircuits.Cash.Proof.left0 ℝ _ q160 q197 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q159) RankCircuits.Cash.Proof.z q197 q234 (@RankCircuits.Cash.Proof.azl ℝ q16 q197)
     have q236 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q235 (@RankCircuits.Cash.Proof.aj ℝ q16 q197 q230)
     have q237 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.node q197 q230) q166
     have q238 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q236 q237
     have q240 := RankCircuits.Cash.Proof.preB q8 _ _ _ 300 500 (@RankCircuits.Cash.Proof.epsR ℝ q16 q49)
     have q241 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q240 rfl
     have q242 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q6 q193 q21 _ 60 q240) rfl
     let q243 := RankCircuits.Cash.Proof.pre q8 800 q49
     let q244 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q243
     let q245 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q6 60 q243)
     have q246 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q241 q242 (@RankCircuits.Cash.Proof.aj ℝ q16 q244 q245)
     have q247 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q3 _ q21 _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ q6 q92 q21 _ 57
       (@RankCircuits.Cash.Proof.preB ℝ _ q8 q64 _ q64 300 500 (@RankCircuits.Cash.Proof.epsR ℝ q16 q64)))) rfl
     have q248 := RankCircuits.Cash.Proof.preL q6 _ _ _ 57 (@RankCircuits.Cash.Proof.epsL ℝ q16 q21)
     have q249 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q248 rfl
     have q250 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q247 q249 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q251 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q246 q250 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q253 := @RankCircuits.Cash.Proof.normAtom ℝ q16 (we (port s t))
     let q254 := Bundle.turn (Bundle.single (Palette.W P) (supplier P k)) e
     let q255 := we q254
     let q256 := RankCircuits.Cash.Proof.pre q255 1 RankCircuits.Cash.Proof.eps
     let q257 := RankCircuits.Cash.Proof.pre (we (port s t)) 1 RankCircuits.Cash.Proof.eps
     have q258 := @RankCircuits.Cash.Proof.ajs ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q256) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q257)
     have q259 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q16 q255) q253 q258
     have q260 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨12, 0, 0⟩) (⟨1, 0, 0⟩) (⟨12, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q16 q257) rfl
     have q261 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨12, 0, 0⟩) (⟨1, 0, 0⟩) (⟨12, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q16 q256) (@Eq.refl Bool true)
     let q262 := RankCircuits.Cash.Proof.leaf ⟨12, 0, 0⟩ q257
     let q263 := RankCircuits.Cash.Proof.leaf ⟨12, 0, 0⟩ q256
     have q264 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q260 q261 (@RankCircuits.Cash.Proof.aj ℝ q16 q262 q263)
     have q265 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q16 12) q259 q264
     have q266 := @RankCircuits.Cash.Proof.normAtom ℝ q16 ((s.mask.tag t).rate)
     let q267 := wr q254
     let q268 := RankCircuits.Cash.Proof.pre q267 1 RankCircuits.Cash.Proof.eps
     let q269 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q268
     let q270 := RankCircuits.Cash.Proof.pre (s.mask.tag t).rate 1 RankCircuits.Cash.Proof.eps
     let q271 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q270
     have q272 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q16 q267) q266 (@RankCircuits.Cash.Proof.aj ℝ q16 q269 q271)
     let q273 := RankCircuits.Cash.Proof.node q269 q262
     let q274 := RankCircuits.Cash.Proof.node q271 q263
     have q275 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q16 q269 q262) (@RankCircuits.Cash.Proof.aj ℝ q16 q271 q263) (@RankCircuits.Cash.Proof.aj ℝ q16 q273 q274)
     have q276 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q272 q265 q275
     have q277 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q278 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q64
     have q279 := @RankCircuits.Cash.Proof.normNeg ℝ _ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q64) q278 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q4) q277
     have q280 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.node q278 q273) q274
     have q281 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q16 q273 q278) q280
     have q282 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q276 q279 q281
     have q283 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q282 d
     have q284 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q268 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q285 := @RankCircuits.Cash.Proof.normNeg ℝ _ q267 q269 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q268) (@RankCircuits.Cash.Proof.normAtom ℝ q16 q267) q284
     have q286 := @RankCircuits.Cash.Proof.azl ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q268)
     have q287 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q16) q285 q286
     have q288 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q287 rate
     have q289 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q16 q268) (@Eq.refl Bool true)
     have q290 := @RankCircuits.Cash.Proof.heqMul ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q268) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q269 q288 q289
     have q291 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q16 q268) rfl
     have q292 := @RankCircuits.Cash.Proof.heqMul ℝ _ q269 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q268) q290 q291
     have q293 := @RankCircuits.Cash.Proof.left0 ℝ _ q269 q262 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q268) RankCircuits.Cash.Proof.z q262 q284 (@RankCircuits.Cash.Proof.azl ℝ q16 q262)
     have q294 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q293 (@RankCircuits.Cash.Proof.aj ℝ q16 q278 q262)
     have q295 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.node q278 q262) q274
     have q296 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q294 q295
     have q297 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q283 q292 q296
     have q298 := RankCircuits.Cash.Proof.preR q8 _ _ _ 500 (@RankCircuits.Cash.Proof.epsR ℝ q16 q64)
     have q299 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q298 rfl
     have q300 := RankCircuits.Cash.Proof.preR q8 _ _ _ 500 (@RankCircuits.Cash.Proof.epsR ℝ q16 q257)
     have q301 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨12, 0, 0⟩) (⟨1, 0, 0⟩) (⟨12, 0, 0⟩) q300 rfl
     let q302 := RankCircuits.Cash.Proof.pre q8 500 q257
     have q303 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q8 500 q64)) (RankCircuits.Cash.Proof.leaf ⟨12, 0, 0⟩ q302)
     have q304 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q299 q301 q303
     have q305 := RankCircuits.Cash.Proof.preR q8 _ _ _ 500 (@RankCircuits.Cash.Proof.epsR ℝ q16 q270)
     have q306 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q305 rfl
     have q307 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q256 RankCircuits.Cash.Proof.eps q256 500 (@RankCircuits.Cash.Proof.epsR ℝ q16 q256)
     have q308 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨12, 0, 0⟩) (⟨1, 0, 0⟩) (⟨12, 0, 0⟩) q307 (@Eq.refl Bool true)
     let q309 := RankCircuits.Cash.Proof.pre q8 500 q270
     let q310 := RankCircuits.Cash.Proof.pre q8 500 q256
     have q311 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q309) (RankCircuits.Cash.Proof.leaf ⟨12, 0, 0⟩ q310)
     have q312 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q306 q308 q311
     have q313 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q304 q312 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q314 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q297 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q40 rfl) q313
     let q315 := q8 ^ 500
     let q316 := RankCircuits.Cash.Proof.pre q315⁻¹ 1 RankCircuits.Cash.Proof.eps
     have q317 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q16 q316) (@Eq.refl Bool true)
     have q318 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q16) (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q315⁻¹)) q317
     have q319 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q16 1 q315) q318
     have q320 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q256 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q321 := @RankCircuits.Cash.Proof.normNeg ℝ _ q255 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q256) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q256) (@RankCircuits.Cash.Proof.normAtom ℝ q16 q255) q320
     let q322 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q316
     have q323 := @RankCircuits.Cash.Proof.aj ℝ q16 q322 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q256)
     have q324 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q319 q321 q323
     have q325 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q324 err'
     have q326 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q307 rfl
     have q327 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q316 RankCircuits.Cash.Proof.eps q316 500 (@RankCircuits.Cash.Proof.epsR ℝ q16 q316)
     have q328 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q327 (@Eq.refl Bool true)
     let q329 := RankCircuits.Cash.Proof.pre q8 500 q316
     let q330 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q329
     have q331 := @RankCircuits.Cash.Proof.aj ℝ q16 q330 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q310)
     have q332 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q328 q326 q331
     have q333 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q325 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q40 rfl) q332
     have q334 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 3 3 q115) rfl
     have q335 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 2 1 q115) rfl
     have q336 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q117 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q8) q335
     have q337 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q336 q334
     have q338 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 6 1 q115) rfl
     have q339 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q337 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q8) q338
     have q340 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 7 7 q115) rfl
     have q341 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q339 q340
     have q342 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 14 1 q115) rfl
     have q343 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q341 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q8) q342
     have q344 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 15 15 q115) rfl
     have q345 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q343 q344
     have q346 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 30 1 q115) rfl
     have q347 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q345 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q8) q346
     have q348 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 31 31 q115) rfl
     have q349 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q347 q348
     have q350 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 62 62 q115) rfl
     have q351 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q349 q350
     have q352 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 124 1 q115) rfl
     have q353 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q351 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q8) q352
     have q354 := RankCircuits.Cash.Proof.preB q8 _ _ _ 125 125 q115
     have q355 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q354 rfl
     have q356 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q353 q355
     have q357 := RankCircuits.Cash.Proof.preB q8 _ _ _ 250 250 q115
     have q358 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q357 rfl
     have q359 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q356 q358
     have q360 := RankCircuits.Cash.Proof.preL q8 _ _ _ 500 (@RankCircuits.Cash.Proof.epsL ℝ q16 q316)
     have q361 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q360 rfl
     have q362 := @RankCircuits.Cash.Proof.ajs ℝ q16 q330 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q363 := Grains.Proof.invert q315 q45 q322 q330 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q330) q359 (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q315⁻¹)) (Grains.Proof.pos
       (⟨1, 0, 0⟩) _ q40 rfl) q361 q362
     have q364 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q115 rfl
     have q365 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q16 q329) (@Eq.refl Bool true)
     have q366 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q329)
     have q367 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q364 q365 q366
     have q368 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q333 (RankCircuits.Cash.Proof.heqMul _ _ _ q363 q367) (@RankCircuits.Cash.Proof.left0 ℝ _ q330 _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q330 _ _
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q329 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q369 := Grains.Proof.pos (⟨12, 0, 0⟩) _ Grains.Proof.eps_pos rfl
     have q370 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨12, 0, 0⟩) (⟨12, 0, 0⟩) q115 rfl
     have q371 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨12, 0, 0⟩) (⟨0, 12, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q16 q310) (@Eq.refl Bool true)
     have q372 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨12, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 12, 0⟩ q310)
     have q373 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q370 q371 q372
     have q374 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q368 q369 q373
     have q375 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q314 q374 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
       (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q310 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
       (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q376 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q3 _ _ _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q6 _ _ _ 57 (@RankCircuits.Cash.Proof.preB ℝ _ q8 q64 _ q64 500 300
       (@RankCircuits.Cash.Proof.epsR ℝ q16 q64)))) rfl
     let q377 := RankCircuits.Cash.Proof.pre q3 1 (RankCircuits.Cash.Proof.pre q6 57 (RankCircuits.Cash.Proof.pre q8 300 RankCircuits.Cash.Proof.eps))
     have q378 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨12, 0, 0⟩) (⟨1, 0, 0⟩) (⟨12, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q16 q377) (@Eq.refl Bool true)
     let q379 := RankCircuits.Cash.Proof.leaf ⟨12, 0, 0⟩ q377
     let q380 := RankCircuits.Cash.Proof.pre q3 1 (RankCircuits.Cash.Proof.pre q6 57 (RankCircuits.Cash.Proof.pre q8 800 q64))
     have q381 := @RankCircuits.Cash.Proof.aj ℝ q16 q379 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q380)
     have q382 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q378 q376 q381
     have q383 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨12, 0, 0⟩) (⟨1, 0, 0⟩) (⟨12, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q3 q302 _ _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q6 q302 _ _ 57
       (@RankCircuits.Cash.Proof.preB ℝ _ q8 q257 _ q257 500 300 (@RankCircuits.Cash.Proof.epsR ℝ q16 q257)))) rfl
     have q384 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q382 q383 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q385 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q3 q309 _ _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q6 q309 _ _ 57
       (@RankCircuits.Cash.Proof.preB ℝ _ q8 q270 _ q270 500 300 (@RankCircuits.Cash.Proof.epsR ℝ q16 q270)))) rfl
     have q386 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q384 q385 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q387 := Grains.Proof.pos (⟨1, 0, 0⟩) _ (@Grains.Proof.pre_pos q3 1 _ q13 (@Grains.Proof.pre_pos q6 57 _ (Grains.Proof.lower _ _ _ q13 q14) q63)) rfl
     have q388 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q375 q387 q386
     let q389 := RankCircuits.Cash.Proof.leaf ⟨12, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 (RankCircuits.Cash.Proof.pre q6 57 (RankCircuits.Cash.Proof.pre q8 800 q257)))
     let q390 := RankCircuits.Cash.Proof.node q244 q389
     have q391 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q16 q244 q389) (@RankCircuits.Cash.Proof.aj ℝ q16 q390 q245)
     have q392 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q380 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q393 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q24
     have q394 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q392 (@RankCircuits.Cash.Proof.azr ℝ q16 q393)
     have q395 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q394 (@RankCircuits.Cash.Proof.aj ℝ q16 q379 q393)
     let q396 := RankCircuits.Cash.Proof.node q390 q245
     let q397 := RankCircuits.Cash.Proof.node q379 q393
     have q398 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q391 q395 (@RankCircuits.Cash.Proof.aj ℝ q16 q396 q397)
     have q399 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 (RankCircuits.Cash.Proof.pre q6 57 (RankCircuits.Cash.Proof.pre q8 800 q270))))
       (RankCircuits.Cash.Proof.node q396 q397)
     have q400 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q398 q399
     have q402 := RankCircuits.Cash.Proof.preB q8 _ _ _ 300 500 (@RankCircuits.Cash.Proof.epsL ℝ q16 q270)
     have q403 := RankCircuits.Cash.Proof.preR q3 _ _ _ 1 (RankCircuits.Cash.Proof.preR q6 _ _ _ 57 q402)
     have q404 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q403 rfl
     have q405 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨12, 0, 0⟩) (⟨12, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q3 _ _ _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q6 _ q302 _ 57
       (@RankCircuits.Cash.Proof.preB ℝ _ q8 _ q257 q257 300 500 (@RankCircuits.Cash.Proof.epsL ℝ q16 q257)))) rfl
     have q406 := RankCircuits.Cash.Proof.preB q8 _ _ _ 300 500 (@RankCircuits.Cash.Proof.epsL ℝ q16 q49)
     have q407 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q406 rfl
     have q408 := @RankCircuits.Cash.Proof.mulR ℝ _ (RankCircuits.Cash.Proof.leaf ⟨12, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 (RankCircuits.Cash.Proof.pre q6 57 q302))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q53)
       (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q8 300 RankCircuits.Cash.Proof.eps)) q389 q244 q390 q405 q407 (@RankCircuits.Cash.Proof.ajs ℝ q16 q389 q244)
     have q409 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q6 _ _ _ 60 q406) rfl
     have q410 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q408 q409 (@RankCircuits.Cash.Proof.aj ℝ q16 q390 q245)
     have q411 := @RankCircuits.Cash.Proof.epsR ℝ q16 (RankCircuits.Cash.Proof.pre q8 300 RankCircuits.Cash.Proof.eps)
     have q412 := RankCircuits.Cash.Proof.preR q3 _ _ _ 1 (RankCircuits.Cash.Proof.preR q6 _ _ _ 57 q411)
     have q413 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨12, 0, 0⟩) (⟨12, 0, 0⟩) q412 (@Eq.refl Bool true)
     have q414 := RankCircuits.Cash.Proof.preB q8 _ _ _ 300 200 q115
     have q415 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q6 _ _ _ 57 q414) rfl
     have q416 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q413 q415 (@RankCircuits.Cash.Proof.aj ℝ q16 q379 q393)
     have q417 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q410 q416 (@RankCircuits.Cash.Proof.aj ℝ q16 q396 q397)
     have q418 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q404 q417 q399
     have q420 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q3 _ q21 _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ q6 q309 q21 _ 57
       (@RankCircuits.Cash.Proof.preB ℝ _ q8 q270 _ q270 500 500 (@RankCircuits.Cash.Proof.epsR ℝ q16 q270)))) rfl
     have q421 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨12, 0, 0⟩) (⟨1, 0, 0⟩) (⟨12, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q3 _ q21 _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ q6 q302 q21 _ 57
       (@RankCircuits.Cash.Proof.preB ℝ _ q8 q257 _ q257 500 500 (@RankCircuits.Cash.Proof.epsR ℝ q16 q257)))) rfl
     have q422 := RankCircuits.Cash.Proof.preB q8 _ _ _ 500 500 (@RankCircuits.Cash.Proof.epsR ℝ q16 q49)
     have q423 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q422 rfl
     let q424 := RankCircuits.Cash.Proof.pre q3 1 (RankCircuits.Cash.Proof.pre q6 57 (RankCircuits.Cash.Proof.pre q8 1000 q257))
     let q425 := RankCircuits.Cash.Proof.leaf ⟨12, 0, 0⟩ q424
     let q426 := RankCircuits.Cash.Proof.pre q8 1000 q49
     let q427 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q426
     have q428 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q421 q423 (@RankCircuits.Cash.Proof.ajs ℝ q16 q425 q427)
     have q429 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q6 _ _ _ 60 q422) rfl
     let q430 := RankCircuits.Cash.Proof.node q427 q425
     let q431 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q6 60 q426)
     have q432 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q428 q429 (@RankCircuits.Cash.Proof.aj ℝ q16 q430 q431)
     have q433 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨12, 0, 0⟩) (⟨1, 0, 0⟩) (⟨12, 0, 0⟩) (RankCircuits.Cash.Proof.preL q3 _ _ _ 1 q248) rfl
     have q434 := RankCircuits.Cash.Proof.preB q8 _ _ _ 200 500 q115
     have q435 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q6 _ _ _ 57 q434) rfl
     let q436 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q6 57 (RankCircuits.Cash.Proof.pre q8 700 RankCircuits.Cash.Proof.eps))
     have q437 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨12, 0, 0⟩ q27) q436
     have q438 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q433 q435 q437
     have q439 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q432 q438 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q440 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q420 q439 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q442 := Ready.rate_high (Near.ready (@near_base P E W B s)) h
     have q443 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q16 q5) q319 (@RankCircuits.Cash.Proof.ajs ℝ _ _ q322)
     have q444 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q270 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q445 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q270
     have q446 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q49) q445
     have q447 := @RankCircuits.Cash.Proof.aj ℝ q16 q322 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q49) q445)
     have q448 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q446 q447
     have q449 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q443 (RankCircuits.Cash.Proof.normNeg _ _ _ q266 q444) q448
     have q450 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q449 q442
     have q451 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q305 rfl
     let q452 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q309
     have q453 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q52 q451 (@RankCircuits.Cash.Proof.aj ℝ q16 q54 q452)
     have q454 := @RankCircuits.Cash.Proof.aj ℝ q16 q330 (RankCircuits.Cash.Proof.node q54 q452)
     have q455 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q328 q453 q454
     have q456 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q450 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q40 rfl) q455
     have q457 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q456 (RankCircuits.Cash.Proof.heqMul _ _ _ q363 q367) (@RankCircuits.Cash.Proof.left0 ℝ _ q330 _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q330 _ _
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q329 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q458 := Grains.Proof.pre_pos _ 57 _ (Grains.Proof.lower _ _ _ q13 q14) q40
     have q459 := Grains.Proof.pos (⟨1, 0, 0⟩) _ (Grains.Proof.pre_pos _ 1 _ q13 q458) rfl
     have q460 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q16 q27) rfl
     have q461 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q3 q309 q24 _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q6 q309 q21 _ 57
       (@RankCircuits.Cash.Proof.preB ℝ _ q8 q270 _ q270 500 500 (@RankCircuits.Cash.Proof.epsR ℝ q16 q270)))) rfl
     have q462 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q3 q53 q24 _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q6 q53 q21 q426 57 q422)) rfl
     let q463 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 (RankCircuits.Cash.Proof.pre q6 57 q426))
     let q464 := RankCircuits.Cash.Proof.pre q3 1 (RankCircuits.Cash.Proof.pre q6 57 (RankCircuits.Cash.Proof.pre q8 1000 q270))
     have q465 := @RankCircuits.Cash.Proof.aj ℝ q16 q463 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q464)
     have q466 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q462 q461 q465
     have q467 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q460 q466 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q468 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q457 q459 q467
     have q469 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q464 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q470 := @RankCircuits.Cash.Proof.right1 ℝ _ q463 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q464) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q464) RankCircuits.Cash.Proof.z q463 q469 (@RankCircuits.Cash.Proof.azr ℝ q16 q463)
     have q471 := @RankCircuits.Cash.Proof.aLeaf ℝ q16 q27 (⟨12, 0, 0⟩) (⟨1, 0, 0⟩) (⟨13, 0, 0⟩) rfl
     let q472 := RankCircuits.Cash.Proof.leaf ⟨13, 0, 0⟩ q27
     have q473 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q471 (@RankCircuits.Cash.Proof.aj ℝ q16 q472 q436)
     let q474 := RankCircuits.Cash.Proof.node q430 q431
     let q475 := RankCircuits.Cash.Proof.node q472 q436
     have q476 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q473 (@RankCircuits.Cash.Proof.aj ℝ q16 q474 q475)
     have q477 := @RankCircuits.Cash.Proof.aj ℝ q16 q463 (RankCircuits.Cash.Proof.node q474 q475)
     have q478 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q470 q476 q477
     have q480 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q3 q21 _ _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q6 q21 q53 q426 57
       (@RankCircuits.Cash.Proof.preB ℝ _ q8 _ q49 q49 500 500 (@RankCircuits.Cash.Proof.epsL ℝ q16 q49)))) rfl
     have q481 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨12, 0, 0⟩) (⟨12, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q3 q21 _ _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q6 q21 q302 _ 57
       (@RankCircuits.Cash.Proof.preB ℝ _ q8 _ q257 q257 500 500 (@RankCircuits.Cash.Proof.epsL ℝ q16 q257)))) rfl
     have q482 := RankCircuits.Cash.Proof.preB q8 _ _ _ 500 500 (@RankCircuits.Cash.Proof.epsL ℝ q16 q49)
     have q483 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q482 rfl
     have q484 := @RankCircuits.Cash.Proof.mulR ℝ _ (RankCircuits.Cash.Proof.leaf ⟨12, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 (RankCircuits.Cash.Proof.pre q6 57 q302))) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ q53) q45 q425 q427 q430 q481 q483 (@RankCircuits.Cash.Proof.ajs ℝ q16 q425 q427)
     have q485 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q6 _ _ _ 60 q482) rfl
     have q486 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q484 q485 (@RankCircuits.Cash.Proof.aj ℝ q16 q430 q431)
     have q487 := RankCircuits.Cash.Proof.preR q6 _ _ _ 57 (@RankCircuits.Cash.Proof.epsR ℝ q16 q21)
     have q488 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨13, 0, 0⟩) (⟨13, 0, 0⟩) (RankCircuits.Cash.Proof.preR q3 _ _ _ 1 q487) rfl
     have q489 := RankCircuits.Cash.Proof.preB q8 _ _ _ 500 200 q115
     have q490 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q6 _ _ _ 57 q489) rfl
     have q491 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q488 q490 (@RankCircuits.Cash.Proof.aj ℝ q16 q472 q436)
     have q492 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q486 q491 (@RankCircuits.Cash.Proof.aj ℝ q16 q474 q475)
     have q493 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q480 q492 q477
     have q495 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q3 _ q21 _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ q6 q53 q21 q426 57 q422)) rfl
     have q496 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨13, 0, 0⟩) (⟨1, 0, 0⟩) (⟨13, 0, 0⟩) (RankCircuits.Cash.Proof.preL q3 _ _ _ 1 q248) rfl
     have q497 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q496 q435 (@RankCircuits.Cash.Proof.aj ℝ q16 q472 q436)
     have q498 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q432 q497 (@RankCircuits.Cash.Proof.aj ℝ q16 q474 q475)
     have q499 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q495 q498 q477
     have q501 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q257 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q502 := @RankCircuits.Cash.Proof.aj ℝ q16 q322 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q257)
     have q503 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q319 (RankCircuits.Cash.Proof.normNeg _ _ _ q253 q501) q502
     have q504 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q503 err
     have q505 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q300 rfl
     have q506 := @RankCircuits.Cash.Proof.aj ℝ q16 q330 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q302)
     have q507 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q328 q505 q506
     have q508 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q504 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q40 rfl) q507
     have q509 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q508 (RankCircuits.Cash.Proof.heqMul _ _ _ q363 q367) (@RankCircuits.Cash.Proof.left0 ℝ _ q330 _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q330 _ _
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q329 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q510 := Grains.Proof.pos (⟨12, 0, 0⟩) _ (Grains.Proof.pre_pos _ 1 _ q13 q458) rfl
     have q511 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨12, 0, 0⟩) (⟨12, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q16 q27) rfl
     have q512 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨12, 0, 0⟩) (⟨0, 12, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q3 q302 q24 _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q6 q302 q21 _ 57
       (@RankCircuits.Cash.Proof.preB ℝ _ q8 q257 _ q257 500 500 (@RankCircuits.Cash.Proof.epsR ℝ q16 q257)))) rfl
     have q513 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q511 q512 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q514 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q509 q510 q513
     have q515 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q424 (⟨12, 0, 0⟩) (⟨0, 12, 0⟩) rfl
     have q516 := @RankCircuits.Cash.Proof.left1 ℝ _ q427 q425 (RankCircuits.Cash.Proof.leaf ⟨0, 12, 0⟩ q424) RankCircuits.Cash.Proof.z q427 q515 (@RankCircuits.Cash.Proof.azr ℝ q16 q427)
     have q517 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q516 (@RankCircuits.Cash.Proof.aj ℝ q16 q427 q431)
     have q518 := @RankCircuits.Cash.Proof.aLeaf ℝ q16 q27 (⟨13, 0, 0⟩) (⟨12, 0, 0⟩) (⟨25, 0, 0⟩) rfl
     let q519 := RankCircuits.Cash.Proof.leaf ⟨25, 0, 0⟩ q27
     have q520 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q518 (@RankCircuits.Cash.Proof.aj ℝ q16 q519 q436)
     let q521 := RankCircuits.Cash.Proof.node q427 q431
     let q522 := RankCircuits.Cash.Proof.node q519 q436
     have q523 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q517 q520 (@RankCircuits.Cash.Proof.aj ℝ q16 q521 q522)
     have q524 := @RankCircuits.Cash.Proof.aj ℝ q16 q463 (RankCircuits.Cash.Proof.node q521 q522)
     have q525 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q523 q524
     have q527 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q483 q485 (@RankCircuits.Cash.Proof.aj ℝ q16 q427 q431)
     have q528 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨25, 0, 0⟩) (⟨25, 0, 0⟩) (RankCircuits.Cash.Proof.preR q3 _ _ _ 1 q487) rfl
     have q529 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q528 q490 (@RankCircuits.Cash.Proof.aj ℝ q16 q519 q436)
     have q530 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q527 q529 (@RankCircuits.Cash.Proof.aj ℝ q16 q521 q522)
     have q531 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q480 q530 q524
     have q533 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q59 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q534 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q535 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q536 := @RankCircuits.Cash.Proof.both ℝ _ q54 q56 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q53) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ q55) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q534 q535 q83
     let q537 := RankCircuits.Cash.Proof.leaf ⟨25, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 q149)
     let q538 := RankCircuits.Cash.Proof.pre q8 200 RankCircuits.Cash.Proof.eps
     let q539 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q6 57 q538)
     have q540 := @RankCircuits.Cash.Proof.azl ℝ q16 (RankCircuits.Cash.Proof.node q537 q539)
     have q541 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q536 q540
     have q542 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q533 q541 q540
     have q544 := RankCircuits.Cash.Proof.preL q6 _ _ _ 57 (@RankCircuits.Cash.Proof.epsL ℝ q16 q538)
     have q545 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q544 rfl
     have q546 := RankCircuits.Cash.Proof.preR q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q16 q149)
     have q547 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨25, 0, 0⟩) (⟨25, 0, 0⟩) q546 rfl
     have q548 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q545 q547 (@RankCircuits.Cash.Proof.ajs ℝ q16 q539 q537)
     have q550 := Grains.Proof.step _ _ _ q19 (@Grains.Proof.head _ q8 1000000 _ (@Grains.Proof.tail q6 _ 64 _ q18)) 0 200 _ 200 _ _ (Grains.Proof.nil q8) rfl
     have q551 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q13 q14) (Grains.Proof.head _ _ _ _ q18) 0 0 _ 200000000 RankCircuits.Cash.Proof.eps q538 q550 rfl
     have q552 := Grains.Proof.step _ _ _ q13 q14 0 0 _ 12800000000 RankCircuits.Cash.Proof.eps q538 q551 rfl
     have q553 := Grains.Proof.step _ _ _ q12 (@Grains.Proof.head _ q3 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 1 0 _ 409599999999 RankCircuits.Cash.Proof.eps q538 q552 rfl
     let q554 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
     have q555 := Grains.Proof.step _ _ _ q11 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 13107199999968 q554 q538 q553 rfl
     have q556 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q10 0 0 _ 13107199999968 q554 q538 q555 rfl
     let q557 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q538
     have q558 := Grains.Proof.repay 1000000 13107199999968 13 q554 q538 (RankCircuits.Cash.Proof.node q557 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q554))
       (Grains.Proof.b_one 1000000 rfl) q556 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q559 := @RankCircuits.Cash.Proof.hpos ℝ q16 (⟨1, 0, 39999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
     have q560 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 39999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨1, 0, 39999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q16 q538) rfl
     have q561 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 39999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨0, 25, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q16 q554) rfl
     have q562 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 39999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q538) (RankCircuits.Cash.Proof.leaf ⟨0, 25, 0⟩ q554)
     have q563 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q560 q561 q562
     have q564 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q558 q559 q563
     have q565 := Grains.Proof.pre_pos _ 200 _ q39 Grains.Proof.eps_pos
     have q566 := Grains.Proof.pos (⟨39999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 39999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q565 rfl
     have q567 := @RankCircuits.Cash.Proof.aLeaf ℝ q16 q538 (⟨1, 0, 39999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨39999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 39999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
     have q568 := @RankCircuits.Cash.Proof.aj ℝ q16 q557 (RankCircuits.Cash.Proof.leaf ⟨0, 25, 0⟩ q554)
     have q569 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q567 q568
     have q570 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q564 q566 q569
     have q572 := fun (q1 : ¬q2 + q3 * q4 ≤ credit P t + q5 / q7 + 1 / q9) => have q90 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q89 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
       have q114 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q90 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q63 rfl) q113 :); have q148 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q114
       (RankCircuits.Cash.Proof.heqMul _ _ _ q143 q147) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q141 _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
       (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q141 _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q109 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
       have q170 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q148 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q15 rfl) q169 :); have q207 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q170
       (RankCircuits.Cash.Proof.heqMul _ _ _ q190 q199) q206 :); have q216 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q207 (RankCircuits.Cash.Proof.heqMul _ _ _ q214 q215)
       (@RankCircuits.Cash.Proof.left0 ℝ _ q203 q166 _ q201 _ (@RankCircuits.Cash.Proof.left1 ℝ _ q201 q161 _ _ q201 (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q201))
       (@RankCircuits.Cash.Proof.aj ℝ _ q201 q166)) :); have q239 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q216 q233 q238 :);
       have q252 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q239 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q40 rfl) q251 :);
       have q401 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q252 q388 q400 :); have q419 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos
       (⟨1, 0, 0⟩) _ q63 rfl) q401 q418 :); have q441 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q419 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q40 rfl) q440 :);
       have q479 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q441 q468 q478 :); have q494 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos
       (⟨1, 0, 0⟩) _ q40 rfl) q479 q493 :); have q500 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q494 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q40 rfl) q499 :);
       have q526 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q500 q514 q525 :); have q532 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos
       (⟨1, 0, 0⟩) _ q40 rfl) q526 q531 :); have q543 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q62 q532 q542 :); have q549 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos
       (⟨1, 0, 0⟩) _ q15 rfl) q543 q548 :); have q571 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q549 q570 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q557 _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q538 _ _
       (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q554 _ _ (@Eq.refl Bool true)) q83) :); (RankCircuits.Cash.Proof.hfalse q571 :)
     exact Classical.byContradiction q572)
  · refine ⟨s.port (.seed k),fun _ =>
    s.mask.seed_native k,by simp only [port,_root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_eq, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.card_bag, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.port_seed, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.l_wrap, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_stub, _root_.OAI.NumberTheory.EllipticRank.Inv.Coupon.slots_saw, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Stamp.l_one, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_mk, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_pi, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_read, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Fork.l_input, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusI, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Rename.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.l_portfolio, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_turn, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusK, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_diff, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Tape.slots_block, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_copies, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_noop, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_key, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_tap, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_fuse, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_c, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_ofBag, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_aux, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_proj, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_pi],err,?_⟩
    have cost : (s.port (.seed k)).slots.total toll = P.cost (.key k) := by
      simp only [port,_root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_eq, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.card_bag, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.port_seed, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.l_wrap, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_stub, _root_.OAI.NumberTheory.EllipticRank.Inv.Coupon.slots_saw, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Stamp.l_one, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_mk, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_pi, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_read, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Fork.l_input, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusI, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Rename.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.l_portfolio, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_turn, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusK, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_diff, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Tape.slots_block, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_copies, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_noop, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_key, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_tap, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_fuse, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_c, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_ofBag, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_aux, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_proj, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_pi];
        rfl
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := SlotList.total (Bundle.slots (port s (Catalog.Tok.seed k))) toll
     let q3 := P.s.L
     let q4 := delta s.base.w (port s (Catalog.Tok.seed k)) (port s (Catalog.Tok.seed k))
     let q5 := Shape.vol (Catalog.Tok.shape (Catalog.Tok.seed k))
     let q6 : ℝ := Nat.cast P.s.G
     let q7 := q6 ^ 57
     let q8 : ℝ := Nat.cast (Scale.T P.s)
     let q9 := q8 ^ 300
     have q10 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
     have q11 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q10
     have q12 := Grains.Proof.lower _ _ _ q11 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
     have q13 := Grains.Proof.lower _ _ _ q12 (@Grains.Proof.head _ q3 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q14 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ q3 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q15 := Grains.Proof.pre_pos _ 59 _ (Grains.Proof.lower _ _ _ q13 q14) Grains.Proof.eps_pos
     let q16 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q17 := @RankCircuits.Cash.Proof.certify _ q16 RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q5) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
       (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) v
     have q18 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ q3 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q19 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q13 q14) (Grains.Proof.head _ _ _ _ q18)
     have q20 := Grains.Proof.step _ _ _ q19 (@Grains.Proof.head _ q8 1000000 _ (@Grains.Proof.tail q6 _ 64 _ q18)) 350 350 _ 0 _ _ (Grains.Proof.nil q8) rfl
     let q21 := RankCircuits.Cash.Proof.pre q8 350 RankCircuits.Cash.Proof.eps
     have q22 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q13 q14) (Grains.Proof.head _ _ _ _ q18) 0 0 _ 0 q21 q21 q20 rfl
     have q23 := Grains.Proof.step _ _ _ q13 q14 0 2 _ 2 q21 q21 q22 rfl
     let q24 := RankCircuits.Cash.Proof.pre q6 2 q21
     have q25 := Grains.Proof.step _ _ _ q12 (@Grains.Proof.head _ q3 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 1 0 _ 63 q21 q24 q23 rfl
     let q26 := RankCircuits.Cash.Proof.pre q3 1 q21
     have q27 := Grains.Proof.step _ _ _ q11 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 2016 q26 q24 q25 rfl
     have q28 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q10 0 0 _ 2016 q26 q24 q27 rfl
     let q29 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q24
     have q30 := Grains.Proof.repay 1000000 2016 13 q26 q24 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q26) q29)
       (Grains.Proof.b_one 1000000 rfl) q28 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q31 := @RankCircuits.Cash.Proof.hpos ℝ q16 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
     have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q16 q26) rfl
     have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q16 q24) rfl
     let q34 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q26
     have q35 := @RankCircuits.Cash.Proof.aj ℝ q16 q34 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q24)
     have q36 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q32 q33 q35
     have q37 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q30 q31 q36
     have q38 := Grains.Proof.lower _ _ _ q19 (@Grains.Proof.head _ q8 1000000 _ (@Grains.Proof.tail q6 _ 64 _ q18))
     have q39 := Grains.Proof.pre_pos _ 350 _ q38 Grains.Proof.eps_pos
     have q40 := Grains.Proof.pre_pos _ 2 _ (Grains.Proof.lower _ _ _ q13 q14) q39
     have q41 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q40 rfl
     have q42 := @RankCircuits.Cash.Proof.aLeaf ℝ q16 q24 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
     have q43 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q42 (@RankCircuits.Cash.Proof.aj ℝ q16 q34 q29)
     have q44 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q37 q41 q43
     let q45 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
     have q46 := RankCircuits.Cash.Proof.preR q8 _ _ _ 350 (@RankCircuits.Cash.Proof.epsR ℝ q16 q45)
     have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q3 _ _ _ 1 q46) (@Eq.refl Bool true)
     have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q6 q45 q21 _ 2 q46) rfl
     let q49 := RankCircuits.Cash.Proof.pre q8 350 q45
     let q50 := RankCircuits.Cash.Proof.pre q3 1 q49
     let q51 := RankCircuits.Cash.Proof.pre q6 2 q49
     have q52 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q50) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q51)
     have q53 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q47 q48 q52
     have q54 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q17 q44 q53
     let q55 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
     have q56 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q16 q55)
     have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 (@Eq.refl Bool true)
     have q58 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q16 q3) (@RankCircuits.Cash.Proof.normAtom ℝ q16 q4) q57
     let q59 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
     let q60 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q59
     have q61 := @RankCircuits.Cash.Proof.ajs ℝ q16 q60 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 q55))
     have q62 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q16 q2) q58 q61
     have q63 := @RankCircuits.Cash.Proof.normAtom ℝ q16 (credit P (Catalog.Tok.seed k))
     let q64 := RankCircuits.Cash.Proof.pre q7⁻¹ 1 RankCircuits.Cash.Proof.eps
     have q65 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q16 q64)
     have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q65 (@Eq.refl Bool true)
     have q67 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q16 q5) (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q7⁻¹)) q66
     have q68 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q16 q5 q7) q67
     have q69 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q63 q68 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let q70 := RankCircuits.Cash.Proof.pre q9⁻¹ 1 RankCircuits.Cash.Proof.eps
     have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q16 q70) (@Eq.refl Bool true)
     have q72 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q16) (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q9⁻¹)) q71
     have q73 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q16 1 q9) q72
     have q74 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q69 q73 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     let q75 := RankCircuits.Cash.Proof.pre (credit P (Catalog.Tok.seed k)) 1 RankCircuits.Cash.Proof.eps
     have q76 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q75 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q77 := @RankCircuits.Cash.Proof.azl ℝ q16 RankCircuits.Cash.Proof.z
     have q78 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q79 := RankCircuits.Cash.Proof.pre q5 1 q64
     have q80 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q79 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q81 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q78 q80 q77
     have q82 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q76 q81 q77
     have q83 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q62 (RankCircuits.Cash.Proof.normNeg _ _ _ q74 q82) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ q60 _ _ _
       (@RankCircuits.Cash.Proof.ajs ℝ _ q60 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q85 := Grains.Proof.pre_pos _ 300 _ q38 Grains.Proof.eps_pos
     have q86 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q55 RankCircuits.Cash.Proof.eps q55 300 (@RankCircuits.Cash.Proof.epsR ℝ q16 q55)
     let q87 := RankCircuits.Cash.Proof.pre q8 300 RankCircuits.Cash.Proof.eps
     let q88 := RankCircuits.Cash.Proof.pre q8 300 q55
     have q89 := @RankCircuits.Cash.Proof.preL ℝ _ q3 q55 q87 q88 1 q86
     have q90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q89 (@Eq.refl Bool true)
     have q91 := RankCircuits.Cash.Proof.preR q8 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ q16 q75)
     have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q91 rfl
     have q93 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q59 RankCircuits.Cash.Proof.eps q59 300 (@RankCircuits.Cash.Proof.epsR ℝ q16 q59)
     have q94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q93 (@Eq.refl Bool true)
     let q95 := RankCircuits.Cash.Proof.pre q8 300 q75
     let q96 := RankCircuits.Cash.Proof.pre q8 300 q59
     have q97 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q95) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q96)
     have q98 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q92 q94 q97
     have q99 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q90 q98 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q100 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q70 RankCircuits.Cash.Proof.eps q70 300 (@RankCircuits.Cash.Proof.epsR ℝ q16 q70)
     have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q100 (@Eq.refl Bool true)
     have q102 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q79 RankCircuits.Cash.Proof.eps q79 300 (@RankCircuits.Cash.Proof.epsR ℝ q16 q79)
     have q103 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q102 (@Eq.refl Bool true)
     let q104 := RankCircuits.Cash.Proof.pre q8 300 q70
     let q105 := RankCircuits.Cash.Proof.pre q8 300 q79
     have q106 := @RankCircuits.Cash.Proof.ajs ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q104) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q105)
     have q107 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q101 q103 q106
     have q108 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q99 q107 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q110 := @RankCircuits.Cash.Proof.epsL ℝ q16 RankCircuits.Cash.Proof.eps
     have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 1 1 q110) rfl
     have q112 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q8 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q8)) q111
     have q113 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 2 2 q110) rfl
     have q114 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q112 q113
     have q115 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 4 4 q110) rfl
     have q116 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q114 q115
     have q117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 8 1 q110) rfl
     have q118 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q116 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q8) q117
     have q119 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 9 9 q110) rfl
     have q120 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q118 q119
     have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 18 18 q110) rfl
     have q122 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q120 q121
     have q123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 36 1 q110) rfl
     have q124 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q122 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q8) q123
     have q125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 37 37 q110) rfl
     have q126 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q124 q125
     have q127 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 74 1 q110) rfl
     have q128 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q126 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q8) q127
     have q129 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 75 75 q110) rfl
     have q130 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q128 q129
     have q131 := RankCircuits.Cash.Proof.preB q8 _ _ _ 150 150 q110
     have q132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q131 rfl
     have q133 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q130 q132
     have q134 := RankCircuits.Cash.Proof.preL q8 _ _ _ 300 (@RankCircuits.Cash.Proof.epsL ℝ q16 q70)
     have q135 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q134 rfl
     let q136 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q104
     have q137 := @RankCircuits.Cash.Proof.ajs ℝ q16 q136 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q138 := Grains.Proof.invert _ _ _ _ _ q133 (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q9⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q85 rfl) q135 q137
     have q139 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q110 rfl
     have q140 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q16 q104) (@Eq.refl Bool true)
     have q141 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q136
     have q142 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q136 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q136 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q136) q139 q140 q141
     have q144 := Grains.Proof.pre_pos _ 57 _ (Grains.Proof.lower _ _ _ q13 q14) Grains.Proof.eps_pos
     have q145 := @RankCircuits.Cash.Proof.epsL ℝ q16 (RankCircuits.Cash.Proof.pre q6 57 RankCircuits.Cash.Proof.eps)
     have q146 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q145 rfl
     have q147 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q88 RankCircuits.Cash.Proof.eps q88 57 (@RankCircuits.Cash.Proof.epsR ℝ q16 q88)
     have q148 := @RankCircuits.Cash.Proof.preL ℝ _ q3 q88 (RankCircuits.Cash.Proof.pre q6 57 RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.pre q6 57 q88) 1 q147
     have q149 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q148 (@Eq.refl Bool true)
     have q150 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q146 q149 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q151 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q95 RankCircuits.Cash.Proof.eps q95 57 (@RankCircuits.Cash.Proof.epsR ℝ q16 q95)
     have q152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q151 (@Eq.refl Bool true)
     have q153 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q96 RankCircuits.Cash.Proof.eps q96 57 (@RankCircuits.Cash.Proof.epsR ℝ q16 q96)
     have q154 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q153 (@Eq.refl Bool true)
     let q155 := RankCircuits.Cash.Proof.pre q6 57 q95
     let q156 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q155
     let q157 := RankCircuits.Cash.Proof.pre q6 57 q96
     let q158 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q157
     have q159 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q152 q154 (@RankCircuits.Cash.Proof.aj ℝ q16 q156 q158)
     have q160 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q150 q159 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q161 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q105 RankCircuits.Cash.Proof.eps q105 57 (@RankCircuits.Cash.Proof.epsR ℝ q16 q105)
     have q162 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q161 (@Eq.refl Bool true)
     let q163 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 (RankCircuits.Cash.Proof.pre q6 57 q88))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
       (RankCircuits.Cash.Proof.pre q6 57 RankCircuits.Cash.Proof.eps))
     let q164 := RankCircuits.Cash.Proof.pre q6 57 q105
     have q165 := @RankCircuits.Cash.Proof.ajs ℝ q16 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q156 q158) q163) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q164)
     have q166 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q160 q162 q165
     have q168 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 2 1 q110) rfl
     have q169 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 1 1 q110) rfl
     have q170 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q6 _ (@RankCircuits.Cash.Proof.normAtom ℝ q16 q6)) q169
     have q171 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q170 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q6) q168
     have q172 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 3 3 q110) rfl
     have q173 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q171 q172
     have q174 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 6 1 q110) rfl
     have q175 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q173 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q6) q174
     have q176 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 7 7 q110) rfl
     have q177 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q175 q176
     have q178 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 14 14 q110) rfl
     have q179 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q177 q178
     have q180 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 28 28 q110) rfl
     have q181 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q179 q180
     have q182 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 56 1 q110) rfl
     have q183 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q181 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q6) q182
     have q184 := RankCircuits.Cash.Proof.preL q6 _ _ _ 57 (@RankCircuits.Cash.Proof.epsL ℝ q16 q64)
     have q185 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q184 rfl
     have q186 := @RankCircuits.Cash.Proof.ajs ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 57 q64)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q187 := Grains.Proof.invert _ _ _ _ _ q183 (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q7⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q144 rfl) q185 q186
     have q188 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q64 RankCircuits.Cash.Proof.eps q64 1 (@RankCircuits.Cash.Proof.epsR ℝ q16 q64)
     have q189 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q64 q45 q79 300 q188
     let q190 := RankCircuits.Cash.Proof.pre q8 300 q45
     have q191 := @RankCircuits.Cash.Proof.preL ℝ _ q6 q64 q190 q105 57 q189
     have q192 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q191 rfl
     have q193 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q16 q190) (@Eq.refl Bool true)
     let q194 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q190
     have q195 := @RankCircuits.Cash.Proof.ajs ℝ q16 q194 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q164)
     have q196 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q193 q192 q195
     have q197 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q164 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q198 := RankCircuits.Cash.Proof.node q156 q194
     have q199 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q16 q156 q194) (@RankCircuits.Cash.Proof.aj ℝ q16 q198 q158)
     let q200 := RankCircuits.Cash.Proof.node q198 q158
     have q201 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q199 (@RankCircuits.Cash.Proof.aj ℝ q16 q200 q163)
     have q202 := @RankCircuits.Cash.Proof.azl ℝ q16 (RankCircuits.Cash.Proof.node q200 q163)
     have q203 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q197 q201 q202
     have q205 := @RankCircuits.Cash.Proof.normAtom ℝ q16 (P.cost (Catalog.Slot.key k))
     have q206 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q207 := @RankCircuits.Cash.Proof.normNeg ℝ _ q2 q60 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q59) (@RankCircuits.Cash.Proof.normAtom ℝ q16 q2) q206
     let q208 := RankCircuits.Cash.Proof.pre (P.cost (Catalog.Slot.key k)) 1 RankCircuits.Cash.Proof.eps
     have q209 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q208) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q59)
     have q210 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q205 q207 q209
     have q211 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q210 cost
     have q212 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q16 q208) rfl
     have q213 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q16 q59) rfl
     have q214 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q208) q60
     have q215 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q212 q213 q214
     have q216 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q6 q208 q87 _ 57 (@RankCircuits.Cash.Proof.preR ℝ _ q8 q208 _ q208 300
       (@RankCircuits.Cash.Proof.epsR ℝ q16 q208))) rfl
     have q217 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q6 _ _ _ 57 q93) rfl
     let q218 := RankCircuits.Cash.Proof.pre q6 57 (RankCircuits.Cash.Proof.pre q8 300 q208)
     let q219 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q218
     have q220 := @RankCircuits.Cash.Proof.ajs ℝ q16 q219 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q157)
     have q221 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q216 q217 q220
     have q222 := RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q211 q215) q221
     have q223 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q157 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q224 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q157) q219 q158 RankCircuits.Cash.Proof.z q219 q223 (@RankCircuits.Cash.Proof.azl ℝ q16 q219)
     have q225 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q224 (@RankCircuits.Cash.Proof.aj ℝ q16 q198 q219)
     have q226 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.node q198 q219) q163
     have q227 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q225 q226
     have q229 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ q205 (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ q63 q76) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) c
     have q230 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q16 q75) rfl
     have q231 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q230 q212 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q232 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q6 _ _ _ 57 q91) rfl
     have q233 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q6 q208 q87 _ 57 (@RankCircuits.Cash.Proof.preR ℝ _ q8 q208 _ q208 300
       (@RankCircuits.Cash.Proof.epsR ℝ q16 q208))) rfl
     have q234 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q155) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q218)
     have q235 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q232 q233 q234
     have q236 := RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q229 q231) q235
     have q237 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q218 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q238 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q155 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q239 := @RankCircuits.Cash.Proof.left0 ℝ _ q156 q194 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q155) RankCircuits.Cash.Proof.z q194 q238 (@RankCircuits.Cash.Proof.azl ℝ q16 q194)
     have q240 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q239 q237 (@RankCircuits.Cash.Proof.azr ℝ q16 q194)
     have q241 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q240 (@RankCircuits.Cash.Proof.aj ℝ q16 q194 q163)
     have q243 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q3 _ _ _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q6 q88 q21 _ 57 59
       (@RankCircuits.Cash.Proof.preB ℝ _ q8 q55 _ q55 300 350 (@RankCircuits.Cash.Proof.epsR ℝ q16 q55)))) rfl
     have q244 := RankCircuits.Cash.Proof.preB q6 _ _ _ 57 59 (@RankCircuits.Cash.Proof.epsL ℝ q16 q21)
     have q245 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q244 rfl
     let q246 := RankCircuits.Cash.Proof.pre q3 1 (RankCircuits.Cash.Proof.pre q6 116 (RankCircuits.Cash.Proof.pre q8 650 q55))
     let q247 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q246
     let q248 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q6 116 q21)
     have q249 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q243 q245 (@RankCircuits.Cash.Proof.aj ℝ q16 q247 q248)
     have q250 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q6 q190 q21 _ 59 (@RankCircuits.Cash.Proof.preB ℝ _ q8 q45 _ q45 300 350
       (@RankCircuits.Cash.Proof.epsR ℝ q16 q45))) rfl
     let q251 := RankCircuits.Cash.Proof.pre q8 650 q45
     let q252 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q6 59 q251)
     have q253 := @RankCircuits.Cash.Proof.ajs ℝ q16 q252 (RankCircuits.Cash.Proof.node q247 q248)
     have q254 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q250 q249 q253
     have q255 := Grains.Proof.pre_pos _ 59 _ (Grains.Proof.lower _ _ _ q13 q14) q39
     let q257 := q6 ^ 59
     let q258 := RankCircuits.Cash.Proof.pre q257⁻¹ 1 RankCircuits.Cash.Proof.eps
     have q259 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q16 q258)
     have q260 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q259 (@Eq.refl Bool true)
     have q261 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q16 q5) (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q257⁻¹)) q260
     have q262 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q16 q5 q257) q261
     let q263 := q8 ^ 350
     let q264 := RankCircuits.Cash.Proof.pre q263⁻¹ 1 RankCircuits.Cash.Proof.eps
     have q265 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q16 q264) (@Eq.refl Bool true)
     have q266 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q16) (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q263⁻¹)) q265
     have q267 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q16 1 q263) q266
     have q268 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q262 q267 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q269 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q270 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q55
     have q271 := @RankCircuits.Cash.Proof.normNeg ℝ _ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q55) q270 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q4) q269
     let q272 := RankCircuits.Cash.Proof.pre q5 1 q258
     let q273 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q272
     have q274 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.node q273 q270) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q264)
     have q275 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q16 q273 q270) q274
     have q276 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q268 q271 q275
     have q277 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q276 (Near.diag (@near_base P E W B s) h)
     have q278 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q272 RankCircuits.Cash.Proof.eps q272 350 (@RankCircuits.Cash.Proof.epsR ℝ q16 q272)
     have q279 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q278 (@Eq.refl Bool true)
     have q280 := RankCircuits.Cash.Proof.preR q8 _ _ _ 350 (@RankCircuits.Cash.Proof.epsR ℝ q16 q55)
     have q281 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q280 rfl
     let q282 := RankCircuits.Cash.Proof.pre q8 350 q272
     let q283 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q282
     let q284 := RankCircuits.Cash.Proof.pre q8 350 q55
     let q285 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q284
     have q286 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q279 q281 (@RankCircuits.Cash.Proof.ajs ℝ q16 q283 q285)
     have q287 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q264 RankCircuits.Cash.Proof.eps q264 350 (@RankCircuits.Cash.Proof.epsR ℝ q16 q264)
     have q288 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q287 (@Eq.refl Bool true)
     let q289 := RankCircuits.Cash.Proof.pre q8 350 q264
     let q290 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q289
     have q291 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.node q285 q283) q290
     have q292 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q286 q288 q291
     have q293 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q277 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q39 rfl) q292
     have q294 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 5 5 q110) rfl
     have q295 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 4 1 q110) rfl
     have q296 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q114 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q8) q295
     have q297 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q296 q294
     have q298 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 10 10 q110) rfl
     have q299 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q297 q298
     have q300 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 20 1 q110) rfl
     have q301 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q299 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q8) q300
     have q302 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 21 21 q110) rfl
     have q303 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q301 q302
     have q304 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 42 1 q110) rfl
     have q305 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q303 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q8) q304
     have q306 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 43 43 q110) rfl
     have q307 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q305 q306
     have q308 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 86 1 q110) rfl
     have q309 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q307 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q8) q308
     have q310 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 87 87 q110) rfl
     have q311 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q309 q310
     have q312 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 174 1 q110) rfl
     have q313 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q311 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q8) q312
     have q314 := RankCircuits.Cash.Proof.preB q8 _ _ _ 175 175 q110
     have q315 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q314 rfl
     have q316 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q313 q315
     have q317 := RankCircuits.Cash.Proof.preL q8 _ _ _ 350 (@RankCircuits.Cash.Proof.epsL ℝ q16 q264)
     have q318 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q317 rfl
     have q319 := @RankCircuits.Cash.Proof.ajs ℝ q16 q290 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q320 := Grains.Proof.invert q263 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q21) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q264) q290 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q290) q316 (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q263⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q39 rfl) q318 q319
     have q321 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q110 rfl
     have q322 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q16 q289) (@Eq.refl Bool true)
     have q323 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q289)
     have q324 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q321 q322 q323
     have q325 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q293 (RankCircuits.Cash.Proof.heqMul _ _ _ q320 q324) (@RankCircuits.Cash.Proof.both ℝ _ _ q290 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q289 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
     let q326 := RankCircuits.Cash.Proof.pre q6 59 RankCircuits.Cash.Proof.eps
     have q327 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q16 q326) rfl
     have q328 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q284 RankCircuits.Cash.Proof.eps q284 59 (@RankCircuits.Cash.Proof.epsR ℝ q16 q284)
     have q329 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q328 (@Eq.refl Bool true)
     have q330 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q282 RankCircuits.Cash.Proof.eps q282 59 (@RankCircuits.Cash.Proof.epsR ℝ q16 q282)
     have q331 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q330 (@Eq.refl Bool true)
     let q332 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q6 59 q284)
     let q333 := RankCircuits.Cash.Proof.pre q6 59 q282
     have q334 := @RankCircuits.Cash.Proof.aj ℝ q16 q332 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q333)
     have q335 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q329 q331 q334
     have q336 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q327 q335 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q337 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q325 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q15 rfl) q336
     have q338 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 29 29 q110) rfl
     have q339 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 28 1 q110) rfl
     have q340 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q179 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q6) q339
     have q341 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q340 q338
     have q342 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 58 1 q110) rfl
     have q343 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q341 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q6) q342
     have q344 := RankCircuits.Cash.Proof.preL q6 _ _ _ 59 (@RankCircuits.Cash.Proof.epsL ℝ q16 q258)
     have q345 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q344 rfl
     have q346 := @RankCircuits.Cash.Proof.ajs ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 59 q258)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q347 := Grains.Proof.invert _ _ _ _ _ q343 (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q257⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q15 rfl) q345 q346
     have q348 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q16 q49) (@Eq.refl Bool true)
     have q349 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q258 RankCircuits.Cash.Proof.eps q258 1 (@RankCircuits.Cash.Proof.epsR ℝ q16 q258)
     have q350 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q258 q45 q272 350 q349
     have q351 := @RankCircuits.Cash.Proof.preL ℝ _ q6 q258 q49 q282 59 q350
     have q352 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q351 rfl
     let q353 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q49
     have q354 := @RankCircuits.Cash.Proof.aj ℝ q16 q353 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q333)
     have q355 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q348 q352 q354
     have q356 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q333 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q357 := @RankCircuits.Cash.Proof.left1 ℝ _ q332 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q333) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q333) RankCircuits.Cash.Proof.z q332 q356 (@RankCircuits.Cash.Proof.azr ℝ q16 q332)
     let q358 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q326
     have q359 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q357 (@RankCircuits.Cash.Proof.aj ℝ q16 q358 q332)
     have q360 := @RankCircuits.Cash.Proof.aj ℝ q16 q353 (RankCircuits.Cash.Proof.node q358 q332)
     have q361 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q359 q360
     have q362 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q337 (RankCircuits.Cash.Proof.heqMul _ _ _ q347 q355) q361
     have q363 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q3 q49 _ _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q6 q49 q87 q251 57
       (@RankCircuits.Cash.Proof.preB ℝ _ q8 q45 _ q45 350 300 (@RankCircuits.Cash.Proof.epsR ℝ q16 q45)))) rfl
     have q364 := RankCircuits.Cash.Proof.preB q6 _ _ _ 59 57 (@RankCircuits.Cash.Proof.epsL ℝ q16 q87)
     have q365 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q3 _ _ _ 1 q364) (@Eq.refl Bool true)
     have q366 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q3 _ _ _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q6 q284 q87 _ 59 57
       (@RankCircuits.Cash.Proof.preB ℝ _ q8 q55 _ q55 350 300 (@RankCircuits.Cash.Proof.epsR ℝ q16 q55)))) rfl
     have q367 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q365 q366 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q368 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q363 q367 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q369 := Grains.Proof.pos (⟨1, 0, 0⟩) _ (@Grains.Proof.pre_pos q3 1 _ q13 (@Grains.Proof.pre_pos q6 57 q87 (Grains.Proof.lower _ _ _ q13 q14) q85)) rfl
     have q370 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q362 q369 q368
     have q371 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q246 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q372 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 (RankCircuits.Cash.Proof.pre q6 116 q87))
     have q373 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q371 (@RankCircuits.Cash.Proof.azr ℝ q16 q372)
     let q374 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 (RankCircuits.Cash.Proof.pre q6 57 q251))
     have q375 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q373 (@RankCircuits.Cash.Proof.aj ℝ q16 q374 q372)
     let q376 := RankCircuits.Cash.Proof.node q374 q372
     have q377 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q375 (@RankCircuits.Cash.Proof.aj ℝ q16 q376 q248)
     have q378 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.node q376 q248) q252
     have q379 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q377 q378
     have q381 := RankCircuits.Cash.Proof.preB q6 _ _ _ 57 59 (@RankCircuits.Cash.Proof.epsR ℝ q16 q87)
     have q382 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q3 _ _ _ 1 q381) (@Eq.refl Bool true)
     have q383 := RankCircuits.Cash.Proof.preB q8 _ _ _ 300 350 (@RankCircuits.Cash.Proof.epsL ℝ q16 q45)
     have q384 := @RankCircuits.Cash.Proof.preR ℝ _ q3 (RankCircuits.Cash.Proof.pre q6 57 q87) q49 (RankCircuits.Cash.Proof.pre q6 57 q251) 1 (RankCircuits.Cash.Proof.preL q6 _ _ _ 57 q383)
     have q385 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q384 rfl
     have q386 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q382 q385 (@RankCircuits.Cash.Proof.ajs ℝ q16 q372 q374)
     have q387 := RankCircuits.Cash.Proof.preB q8 _ _ _ 300 50 q110
     have q388 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 57 59 q387) rfl
     have q389 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q388 q386 (@RankCircuits.Cash.Proof.ajs ℝ q16 q248 q376)
     have q390 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 57 2 q383) rfl
     have q391 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q389 q390 q378
     have q392 := Grains.Proof.pre_pos _ 57 _ (Grains.Proof.lower _ _ _ q13 q14) q85
     have q394 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q395 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q396 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 q326)
     have q397 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q395 (@RankCircuits.Cash.Proof.azr ℝ q16 q396)
     let q398 := RankCircuits.Cash.Proof.pre q8 50 RankCircuits.Cash.Proof.eps
     let q399 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q6 59 q398)
     have q400 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q397 (@RankCircuits.Cash.Proof.aj ℝ q16 q399 q396)
     have q401 := @RankCircuits.Cash.Proof.azr ℝ q16 (RankCircuits.Cash.Proof.node q399 q396)
     have q402 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q400 q394 q401
     have q404 := RankCircuits.Cash.Proof.preL q6 _ _ _ 59 (@RankCircuits.Cash.Proof.epsL ℝ q16 q398)
     have q405 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q404 rfl
     have q406 := RankCircuits.Cash.Proof.preR q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q16 q326)
     have q407 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q406 rfl
     have q408 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q405 q407 (@RankCircuits.Cash.Proof.aj ℝ q16 q399 q396)
     have q410 := Grains.Proof.step _ _ _ q19 (@Grains.Proof.head _ q8 1000000 _ (@Grains.Proof.tail q6 _ 64 _ q18)) 0 50 _ 50 _ _ (Grains.Proof.nil q8) rfl
     have q411 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q13 q14) (Grains.Proof.head _ _ _ _ q18) 0 0 _ 50000000 RankCircuits.Cash.Proof.eps q398 q410 rfl
     have q412 := Grains.Proof.step _ _ _ q13 q14 0 0 _ 3200000000 RankCircuits.Cash.Proof.eps q398 q411 rfl
     have q413 := Grains.Proof.step _ _ _ q12 (@Grains.Proof.head _ q3 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 1 0 _ 102399999999 RankCircuits.Cash.Proof.eps q398 q412 rfl
     let q414 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
     have q415 := Grains.Proof.step _ _ _ q11 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 3276799999968 q414 q398 q413 rfl
     have q416 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q10 0 0 _ 3276799999968 q414 q398 q415 rfl
     let q417 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q398
     have q418 := Grains.Proof.repay 1000000 3276799999968 13 q414 q398 (RankCircuits.Cash.Proof.node q417 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q414))
       (Grains.Proof.b_one 1000000 rfl) q416 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q419 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q16 q398) rfl
     have q420 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q16 q414) rfl
     have q421 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q398) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q414)
     have q422 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q419 q420 q421
     have q423 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q418 q31 q422
     have q424 := Grains.Proof.pre_pos _ 50 _ q38 Grains.Proof.eps_pos
     have q425 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q424 rfl
     have q426 := @RankCircuits.Cash.Proof.aLeaf ℝ q16 q398 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
     have q427 := @RankCircuits.Cash.Proof.aj ℝ q16 q417 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q414)
     have q428 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q426 q427
     have q429 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q423 q425 q428
     have q431 := fun (q1 : ¬q2 + q3 * q4 ≤ credit P (Catalog.Tok.seed k) + q5 / q7 + 1 / q9) => have q84 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q83 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
       have q109 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q84 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q85 rfl) q108 :); have q143 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q109
       (RankCircuits.Cash.Proof.heqMul _ _ _ q138 q142) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q136 _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
       (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q136 _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q104 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
       have q167 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q143 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q144 rfl) q166 :); have q204 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q167
       (RankCircuits.Cash.Proof.heqMul _ _ _ q187 q196) q203 :); have q228 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q204 q222 q227 :);
       have q242 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q228 q236 q241 :); have q256 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q242 (Grains.Proof.pos
       (⟨1, 0, 0⟩) _ q255 rfl) q254 :); have q380 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q256 q370 q379 :);
       have q393 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q392 rfl) q380 q391 :); have q403 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q54 q393 q402 :);
       have q409 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q15 rfl) q403 q408 :); have q430 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q409 q429
       (@RankCircuits.Cash.Proof.both ℝ _ _ _ q417 _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q398 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q414 _ _ (@Eq.refl Bool true)) q77) :);
       (RankCircuits.Cash.Proof.hfalse q430 :)
     exact Classical.byContradiction q431)

/-- Stock whole cargo against credit, using discrepancy subadditivity. -/
theorem stock (c : P.Cargo) (on : B.On c) (size : c.card ≤ P.s.T^40) :
    ∃ (α : Shape P.g) (a b : Bundle P.W α),
      s.mask.Represents b c ∧ s.base.Free a ∧ we a ≤ 1 / (P.s.T : ℝ)^400 ∧
      s.base.equity 0 a b ≤ s.base.pot + dot P.credit c +
        volume c / (P.s.G : ℝ)^57 + 1 / (P.s.T : ℝ)^200 := by
  obtain ⟨l,rfl⟩ := SlotList.bag_onto c
  choose a native small err cost using
    fun j => s.one (t := l.slot j) (.inl (on _ (l.slot_mem j)))
  let b j := s.port (l.slot j)
  have e : s.mask.Represents (.pi b) l.bag := by
    unfold Mask.Represents
    rw [Bundle.l_pi,SlotList.bag_pi]
    change ∑ j, (b j).l.bag = s.mask.load (∑ j, {l.slot j})
    rw [map_sum]
    exact Finset.sum_congr rfl (fun _ _ => s.port_rep _)
  have count : Fintype.card l.I ≤ P.s.T^40 := l.card_bag.symm.trans_le size
  have all : (Bundle.pi a).l.All Port.Native :=
    (SlotList.all_pi ..).mpr native
  have f : s.base.Free (.pi a) := by
    refine ⟨fun j => Or.inl (all j), ?_, (Wallet.Has.native ?_ ?_).swap⟩
    · rw [Bundle.slots_pi,SlotList.size_pi]
      simpa only [small,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] using count
    · exact s.base.has
    · exact all

  refine ⟨_,.pi a,.pi b,e,f,?_,?_⟩
  · rw [we_pi]
    exact (sum_bound err).trans (by (set_option backward.isDefEq.respectTransparency false in
                                     let q2 := Fintype.card l.I
                                     let q3 : ℝ := Nat.cast q2
                                     let q4 : ℝ := Nat.cast (Scale.T P.s)
                                     let q5 := q4 ^ 500
                                     let q6 := q4 ^ 400
                                     have q7 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                     have q8 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q7
                                     have q9 := Grains.Proof.lower _ _ _ q8 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                     have q10 := Grains.Proof.lower _ _ _ q9 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                     have q11 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                     have q12 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                     have q13 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q10 q11) (Grains.Proof.head _ _ _ _ q12)
                                     have q14 := Grains.Proof.lower _ _ _ q13 (@Grains.Proof.head _ q4 1000000 _ (@Grains.Proof.tail _ _ 64 _ q12))
                                     have q15 := Grains.Proof.pre_pos _ 40 _ q14 Grains.Proof.eps_pos
                                     have q16 := Grains.Proof.pre_pos _ 400 _ q14 Grains.Proof.eps_pos
                                     let q17 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                     let q18 := RankCircuits.Cash.Proof.pre q5⁻¹ 1 RankCircuits.Cash.Proof.eps
                                     have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q17 q18) (@Eq.refl Bool true)
                                     have q20 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q17) (@RankCircuits.Cash.Proof.normAtom ℝ q17 (q5⁻¹)) q19
                                     have q21 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q17 1 q5) q20
                                     have q22 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q17 q18)
                                     have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 (@Eq.refl Bool true)
                                     have q24 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q17 q3) q21 q23
                                     let q25 := RankCircuits.Cash.Proof.pre q6⁻¹ 1 RankCircuits.Cash.Proof.eps
                                     have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q17 q25) (@Eq.refl Bool true)
                                     have q27 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q17) (@RankCircuits.Cash.Proof.normAtom ℝ q17 (q6⁻¹)) q26
                                     have q28 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q17 1 q6) q27
                                     have q29 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q30 := @RankCircuits.Cash.Proof.normNeg ℝ _ (1 / q6) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q25) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q25) q28 q29
                                     have q31 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q24 q30 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                     have q33 := Grains.Proof.pre_pos _ 500 _ q14 Grains.Proof.eps_pos
                                     have q34 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q25 RankCircuits.Cash.Proof.eps q25 500 (@RankCircuits.Cash.Proof.epsR ℝ q17 q25)
                                     have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q34 (@Eq.refl Bool true)
                                     let q36 := RankCircuits.Cash.Proof.pre q3 1 q18
                                     have q37 := RankCircuits.Cash.Proof.preR q4 _ _ _ 500 (@RankCircuits.Cash.Proof.epsR ℝ q17 q36)
                                     have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 (@Eq.refl Bool true)
                                     have q39 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 500 q25)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                       (RankCircuits.Cash.Proof.pre q4 500 q36))
                                     have q40 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q35 q38 q39
                                     have q42 := @RankCircuits.Cash.Proof.epsL ℝ q17 RankCircuits.Cash.Proof.eps
                                     have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 1 1 q42) rfl
                                     have q44 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q4 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q4)) q43
                                     have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 2 1 q42) rfl
                                     have q46 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q44 (@RankCircuits.Cash.Proof.normAtom ℝ q17 q4) q45
                                     have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 3 3 q42) rfl
                                     have q48 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q46 q47
                                     have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 6 1 q42) rfl
                                     have q50 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q48 (@RankCircuits.Cash.Proof.normAtom ℝ q17 q4) q49
                                     have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 7 7 q42) rfl
                                     have q52 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q50 q51
                                     have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 14 1 q42) rfl
                                     have q54 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q52 (@RankCircuits.Cash.Proof.normAtom ℝ q17 q4) q53
                                     have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 15 15 q42) rfl
                                     have q56 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q54 q55
                                     have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 30 1 q42) rfl
                                     have q58 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q56 (@RankCircuits.Cash.Proof.normAtom ℝ q17 q4) q57
                                     have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 31 31 q42) rfl
                                     have q60 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q58 q59
                                     have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 62 62 q42) rfl
                                     have q62 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q60 q61
                                     have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 124 1 q42) rfl
                                     have q64 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q62 (@RankCircuits.Cash.Proof.normAtom ℝ q17 q4) q63
                                     have q65 := RankCircuits.Cash.Proof.preB q4 _ _ _ 125 125 q42
                                     have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q65 rfl
                                     have q67 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q64 q66
                                     have q68 := RankCircuits.Cash.Proof.preB q4 _ _ _ 250 250 q42
                                     have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q68 rfl
                                     have q70 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q67 q69
                                     have q71 := RankCircuits.Cash.Proof.preL q4 _ _ _ 500 (@RankCircuits.Cash.Proof.epsL ℝ q17 q18)
                                     have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q71 rfl
                                     have q73 := @RankCircuits.Cash.Proof.ajs ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 500 q18)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                     have q74 := Grains.Proof.invert _ _ _ _ _ q70 (@RankCircuits.Cash.Proof.normAtom ℝ q17 (q5⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q33 rfl) q72 q73
                                     let q75 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
                                     have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q17 q75) rfl
                                     have q77 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q18 RankCircuits.Cash.Proof.eps q18 1 (@RankCircuits.Cash.Proof.epsR ℝ q17 q18)
                                     have q78 := @RankCircuits.Cash.Proof.preL ℝ _ q4 q18 q75 q36 500 q77
                                     have q79 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q78 (@Eq.refl Bool true)
                                     have q80 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q76 q79 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q82 := RankCircuits.Cash.Proof.preB q4 _ _ _ 500 400 (@RankCircuits.Cash.Proof.epsR ℝ q17 q25)
                                     have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q82 rfl
                                     have q84 := RankCircuits.Cash.Proof.preR q4 _ _ _ 400 (@RankCircuits.Cash.Proof.epsR ℝ q17 q75)
                                     have q85 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q84 rfl
                                     let q86 := RankCircuits.Cash.Proof.pre q4 900 q25
                                     let q87 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 400 q75)
                                     have q88 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q86) q87
                                     have q89 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q83 q85 q88
                                     have q91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 12 12 q42) rfl
                                     have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 6 6 q42) rfl
                                     have q93 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q48 q92
                                     have q94 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q93 q91
                                     have q95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 24 1 q42) rfl
                                     have q96 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q94 (@RankCircuits.Cash.Proof.normAtom ℝ q17 q4) q95
                                     have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 25 25 q42) rfl
                                     have q98 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q96 q97
                                     have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 50 50 q42) rfl
                                     have q100 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q98 q99
                                     have q101 := RankCircuits.Cash.Proof.preB q4 _ _ _ 100 100 q42
                                     have q102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q101 rfl
                                     have q103 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q100 q102
                                     have q104 := RankCircuits.Cash.Proof.preB q4 _ _ _ 200 200 q42
                                     have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q104 rfl
                                     have q106 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q103 q105
                                     have q107 := RankCircuits.Cash.Proof.preL q4 _ _ _ 400 (@RankCircuits.Cash.Proof.epsL ℝ q17 q25)
                                     have q108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q107 rfl
                                     have q109 := @RankCircuits.Cash.Proof.ajs ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 400 q25)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                     have q110 := Grains.Proof.invert _ _ _ _ _ q106 (@RankCircuits.Cash.Proof.normAtom ℝ q17 (q6⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q16 rfl) q108 q109
                                     have q111 := @RankCircuits.Cash.Proof.epsL ℝ q17 (RankCircuits.Cash.Proof.pre q4 500 RankCircuits.Cash.Proof.eps)
                                     have q112 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q111 rfl
                                     have q113 := RankCircuits.Cash.Proof.preB q4 _ _ _ 400 500 (@RankCircuits.Cash.Proof.epsR ℝ q17 q25)
                                     have q114 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q113 rfl
                                     let q115 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 500 RankCircuits.Cash.Proof.eps)
                                     have q116 := @RankCircuits.Cash.Proof.aj ℝ q17 q115 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q86)
                                     have q117 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q112 q114 q116
                                     have q119 := RankCircuits.Cash.Proof.preB q4 _ _ _ 400 100 q42
                                     have q120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q119 rfl
                                     have q121 := RankCircuits.Cash.Proof.preL q4 _ _ _ 400 (@RankCircuits.Cash.Proof.epsL ℝ q17 q75)
                                     have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q121 rfl
                                     have q123 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q120 q122 (@RankCircuits.Cash.Proof.aj ℝ q17 q115 q87)
                                     have q125 := @RankCircuits.Cash.Rules.castNatPow ℝ q17 (Scale.T P.s) 40
                                     have q126 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 4 1 q42) rfl
                                     have q127 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 2 2 q42) rfl
                                     have q128 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q44 q127
                                     have q129 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q128 (@RankCircuits.Cash.Proof.normAtom ℝ q17 q4) q126
                                     have q130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 5 5 q42) rfl
                                     have q131 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q129 q130
                                     have q132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 10 10 q42) rfl
                                     have q133 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q131 q132
                                     have q134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 20 20 q42) rfl
                                     have q135 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q133 q134
                                     have q136 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q75 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q137 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q17 q3) q136
                                     have q138 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 40 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q75)
                                     have q139 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q125 q135) q137 q138
                                     have q140 := @RankCircuits.Cash.Proof.sendCmp ℝ q17 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q2 (Scale.T P.s ^ 40 :) count
                                     have q141 := RankCircuits.Cash.Proof.certify _ _ _ _ q139 q140
                                     have q143 := @RankCircuits.Cash.Proof.epsR ℝ q17 (RankCircuits.Cash.Proof.pre q4 40 RankCircuits.Cash.Proof.eps)
                                     have q144 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q143 rfl
                                     have q145 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 40 60 q42) rfl
                                     have q146 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q144 q145 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q148 := Grains.Proof.step _ _ _ q13 (@Grains.Proof.head _ q4 1000000 _ (@Grains.Proof.tail _ _ 64 _ q12)) 0 60 _ 60 _ _ (Grains.Proof.nil q4) rfl
                                     let q149 := RankCircuits.Cash.Proof.pre q4 60 RankCircuits.Cash.Proof.eps
                                     have q150 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q10 q11) (Grains.Proof.head _ _ _ _ q12) 0 0 _ 60000000 RankCircuits.Cash.Proof.eps q149 q148 rfl
                                     have q151 := Grains.Proof.step _ _ _ q10 q11 0 0 _ 3840000000 RankCircuits.Cash.Proof.eps q149 q150 rfl
                                     have q152 := Grains.Proof.step _ _ _ q9 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                       (Scale.grain P.s))))) 0 0 _ 122880000000 RankCircuits.Cash.Proof.eps q149 q151 rfl
                                     have q153 := Grains.Proof.step _ _ _ q8 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 3932160000000 RankCircuits.Cash.Proof.eps q149 q152 rfl
                                     have q154 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q7 0 0 _ 3932160000000 RankCircuits.Cash.Proof.eps q149 q153 rfl
                                     let q155 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q149
                                     have q156 := Grains.Proof.repay 1000000 3932160000000 13 RankCircuits.Cash.Proof.eps q149 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                       ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q155) (Grains.Proof.b_one 1000000 rfl) q154 rfl
                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q157 := @RankCircuits.Cash.Proof.hpos ℝ q17 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                     have q158 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) q42 rfl
                                     have q159 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q17 q149) rfl
                                     have q160 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                       ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q149)
                                     have q161 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q158 q159 q160
                                     have q162 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q156 q157 q161
                                     have q163 := Grains.Proof.pre_pos _ 60 _ q14 Grains.Proof.eps_pos
                                     have q164 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q163 rfl
                                     have q165 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q155
                                     have q166 := @RankCircuits.Cash.Proof.aLeaf ℝ q17 q149 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                       (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                     have q167 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q166 q165
                                     have q168 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q162 q164 q167
                                     have q170 := fun (q1 : ¬q3 * (1 / q5) ≤ 1 / q6) => have q32 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q31 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                                       have q41 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q32 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q33 rfl) q40 :); have q81 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q41
                                       (RankCircuits.Cash.Proof.heqMul _ _ _ q74 q80) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _
                                       (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q90 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q81
                                       (Grains.Proof.pos (⟨1, 0, 0⟩) _ q16 rfl) q89 :); have q118 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q90 (RankCircuits.Cash.Proof.heqMul _ _ _ q110 q117)
                                       (@RankCircuits.Cash.Proof.left0 ℝ _ _ q87 _ q115 _ (@RankCircuits.Cash.Proof.right1 ℝ _ q115 _ _ _ q115 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q86 _ _ (@Eq.refl Bool true))
                                       (@RankCircuits.Cash.Proof.azr ℝ _ q115)) (@RankCircuits.Cash.Proof.aj ℝ _ q115 q87)) :); have q124 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos
                                       (⟨1, 0, 0⟩) _ q16 rfl) q118 q123 :); have q142 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q124 q141 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) q136
                                       (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q147 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q15 rfl) q142 q146 :);
                                       have q169 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q147 q168 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q155 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _
                                       (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q149 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q169 :)
                                     exact Classical.byContradiction q170))
  · have d := s.base.sound.delta_pi a b
      (f.available s.near_base (s.frame e on size))
    have c := Finset.sum_le_sum (s := Finset.univ) (fun j _ => cost j)
    simp only [Finset.sum_add_distrib,div_eq_mul_inv,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,← Finset.mul_sum,← Finset.sum_mul] at c
    rw [State.equity,weight,Bundle.slots_pi,SlotList.total_pi,dot_bag,volume,dot_bag]
    conv_rhs => simp only [SlotList.total]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := State.pot s.base
     let q3 := ∑ i, SlotList.total (Bundle.slots (a i)) toll
     let q4 := P.s.L
     have q5 := @Finite.of_fintype l.I l.fintype
     let q6 := delta s.base.w (Bundle.pi a) (Bundle.pi b)
     let q7 := ∑ i, credit P (l.slot i)
     let q8 := ∑ x, Shape.vol (Catalog.Tok.shape (l.slot x))
     let q9 : ℝ := Nat.cast P.s.G
     let q10 := q9 ^ 57
     let q11 : ℝ := Nat.cast (Scale.T P.s)
     let q12 := q11 ^ 200
     have q13 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
     have q14 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q13
     have q15 := Grains.Proof.lower _ _ _ q14 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
     have q16 := Grains.Proof.lower _ _ _ q15 (@Grains.Proof.head _ q4 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q17 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ q4 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q18 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ q4 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q19 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q16 q17) (Grains.Proof.head _ _ _ _ q18)
     have q20 := Grains.Proof.lower _ _ _ q19 (@Grains.Proof.head _ q11 1000000 _ (@Grains.Proof.tail q9 _ 64 _ q18))
     have q21 := Grains.Proof.pre_pos _ 40 _ q20 Grains.Proof.eps_pos
     let q22 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q23 := ∑ j, delta s.base.w (a j) (b j)
     let q24 := RankCircuits.Cash.Proof.pre q6 1 RankCircuits.Cash.Proof.eps
     have q25 := @RankCircuits.Cash.Proof.cLeaf ℝ q22 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q26 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q22 q6) q25
     let q27 := RankCircuits.Cash.Proof.pre q23 1 RankCircuits.Cash.Proof.eps
     have q28 := @RankCircuits.Cash.Proof.ajs ℝ q22 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q27) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q24)
     have q29 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q22 q23) q26 q28
     have q30 := @RankCircuits.Cash.Proof.certify _ q22 RankCircuits.Cash.Proof.Kind.ge _ _ _ q29 d
     have q31 := @RankCircuits.Cash.Proof.preR ℝ _ q11 q24 RankCircuits.Cash.Proof.eps q24 300 (@RankCircuits.Cash.Proof.epsR ℝ q22 q24)
     have q32 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q24 (RankCircuits.Cash.Proof.pre q11 300 RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.pre q11 300 q24) 1 q31
     have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q32 (@Eq.refl Bool true)
     have q34 := @RankCircuits.Cash.Proof.preR ℝ _ q11 q27 RankCircuits.Cash.Proof.eps q27 300 (@RankCircuits.Cash.Proof.epsR ℝ q22 q27)
     let q35 := RankCircuits.Cash.Proof.pre q11 300 q27
     have q36 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q27 (RankCircuits.Cash.Proof.pre q11 300 RankCircuits.Cash.Proof.eps) q35 1 q34
     have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 (@Eq.refl Bool true)
     have q38 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q33 q37 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q39 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q30 (@Grains.Proof.pos _ _ (@Grains.Proof.pre_pos q4 1 _ q16 (@Grains.Proof.pre_pos q11 300 _ q20 Grains.Proof.eps_pos)) rfl) q38
     have q40 := @RankCircuits.Cash.Proof.epsL ℝ q22 RankCircuits.Cash.Proof.eps
     have q41 := RankCircuits.Cash.Proof.preB (Nat.cast P.s.l) _ _ _ 1 1 q40
     have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
     have q43 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q42
     have q44 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNatZero ℝ q22) q43 (@RankCircuits.Cash.Proof.mzl ℝ _ _)
     have q45 := @RankCircuits.Cash.Proof.azl ℝ q22 RankCircuits.Cash.Proof.z
     have q46 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q22 q4) (RankCircuits.Cash.Proof.normNeg _ _ _ q44 q45) (@RankCircuits.Cash.Proof.azr ℝ _ _)
     have q47 := @RankCircuits.Cash.Proof.preL ℝ _ q4 RankCircuits.Cash.Proof.eps q24 q24 1 (@RankCircuits.Cash.Proof.epsL ℝ q22 q24)
     have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q47 (@Eq.refl Bool true)
     have q49 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q46 (@RankCircuits.Cash.Proof.normAtom ℝ q22 q6) q48
     let q50 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)
     let q51 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
     let q52 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q51
     have q53 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q22 q2) (@RankCircuits.Cash.Proof.normAtom ℝ q22 q3) (@RankCircuits.Cash.Proof.ajs ℝ q22 q50 q52)
     let q54 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 1 q24)
     have q55 := @RankCircuits.Cash.Proof.aj ℝ q22 q52 (RankCircuits.Cash.Proof.node q50 q54)
     have q56 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q22 q50 q54) q55
     have q57 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q53 q49 q56
     let q58 := RankCircuits.Cash.Proof.pre q10⁻¹ 1 RankCircuits.Cash.Proof.eps
     have q59 := RankCircuits.Cash.Proof.preL q8 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q22 q58)
     have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q59 (@Eq.refl Bool true)
     have q61 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q22 q8) (@RankCircuits.Cash.Proof.normAtom ℝ q22 (q10⁻¹)) q60
     have q62 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q22 q8 q10) q61
     let q63 := RankCircuits.Cash.Proof.pre q7 1 RankCircuits.Cash.Proof.eps
     let q64 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q63
     have q65 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q22 q2) (@RankCircuits.Cash.Proof.normAtom ℝ q22 q7) (@RankCircuits.Cash.Proof.aj ℝ q22 q50 q64)
     let q66 := RankCircuits.Cash.Proof.pre q8 1 q58
     let q67 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q66
     have q68 := @RankCircuits.Cash.Proof.aj ℝ q22 q50 (RankCircuits.Cash.Proof.node q64 q67)
     have q69 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q22 q64 q67) q68
     have q70 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q65 q62 q69
     let q71 := RankCircuits.Cash.Proof.pre q12⁻¹ 1 RankCircuits.Cash.Proof.eps
     have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q22 q71) (@Eq.refl Bool true)
     have q73 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q22) (@RankCircuits.Cash.Proof.normAtom ℝ q22 (q12⁻¹)) q72
     have q74 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q22 1 q12) q73
     have q75 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q70 q74 (@RankCircuits.Cash.Proof.left0 ℝ _ q50 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q50 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q76 := @RankCircuits.Cash.Proof.cLeaf ℝ q22 (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q77 := @RankCircuits.Cash.Proof.cLeaf ℝ q22 q71 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q78 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q71
     have q79 := @RankCircuits.Cash.Proof.both ℝ _ q50 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q71) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
       (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)) q78 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q76 q77 q45
     have q80 := @RankCircuits.Cash.Proof.cLeaf ℝ q22 q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q81 := @RankCircuits.Cash.Proof.cLeaf ℝ q22 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q82 := @RankCircuits.Cash.Proof.both ℝ _ q64 q67 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q63) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q66) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q80 q81 q45
     have q83 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q79 q82 q45
     have q84 := @RankCircuits.Cash.Proof.left0 ℝ _ q50 q54 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z q54 q76 (@RankCircuits.Cash.Proof.azl ℝ q22 q54)
     have q85 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q84 (@RankCircuits.Cash.Proof.aj ℝ q22 q54 q78)
     let q86 := RankCircuits.Cash.Proof.node q54 q78
     have q87 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q85 (@RankCircuits.Cash.Proof.aj ℝ q22 q52 q86)
     have q88 := @RankCircuits.Cash.Proof.aj ℝ q22 (RankCircuits.Cash.Proof.node q52 q86) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q63) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q66))
     have q89 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q57 (RankCircuits.Cash.Proof.normNeg _ _ _ q75 q83) (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q87 q88)
     have q91 := Grains.Proof.pre_pos _ 200 _ q20 Grains.Proof.eps_pos
     have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q4 q24 _ _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q11 q24 _ q24 200 (@RankCircuits.Cash.Proof.epsR ℝ q22 q24))) rfl
     have q93 := @RankCircuits.Cash.Proof.preR ℝ _ q11 q71 RankCircuits.Cash.Proof.eps q71 200 (@RankCircuits.Cash.Proof.epsR ℝ q22 q71)
     have q94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q93 (@Eq.refl Bool true)
     let q95 := RankCircuits.Cash.Proof.pre q11 200 q24
     let q96 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 1 q95)
     let q97 := RankCircuits.Cash.Proof.pre q11 200 q71
     let q98 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q97
     have q99 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q92 q94 (@RankCircuits.Cash.Proof.aj ℝ q22 q96 q98)
     have q100 := @RankCircuits.Cash.Proof.preR ℝ _ q11 q51 RankCircuits.Cash.Proof.eps q51 200 (@RankCircuits.Cash.Proof.epsR ℝ q22 q51)
     have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q100 (@Eq.refl Bool true)
     let q102 := RankCircuits.Cash.Proof.pre q11 200 q51
     let q103 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q102
     have q104 := @RankCircuits.Cash.Proof.aj ℝ q22 q103 (RankCircuits.Cash.Proof.node q96 q98)
     have q105 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q101 q99 q104
     have q106 := @RankCircuits.Cash.Proof.preR ℝ _ q11 q63 RankCircuits.Cash.Proof.eps q63 200 (@RankCircuits.Cash.Proof.epsR ℝ q22 q63)
     have q107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q106 (@Eq.refl Bool true)
     have q108 := @RankCircuits.Cash.Proof.preR ℝ _ q11 q66 RankCircuits.Cash.Proof.eps q66 200 (@RankCircuits.Cash.Proof.epsR ℝ q22 q66)
     have q109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q108 (@Eq.refl Bool true)
     let q110 := RankCircuits.Cash.Proof.pre q11 200 q63
     let q111 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q110
     let q112 := RankCircuits.Cash.Proof.pre q11 200 q66
     let q113 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q112
     have q114 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q107 q109 (@RankCircuits.Cash.Proof.aj ℝ q22 q111 q113)
     have q115 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q105 q114 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 2 1 q40) rfl
     have q118 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 1 1 q40) rfl
     have q119 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q11 _ (@RankCircuits.Cash.Proof.normAtom ℝ q22 q11)) q118
     have q120 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q119 (@RankCircuits.Cash.Proof.normAtom ℝ q22 q11) q117
     have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 3 3 q40) rfl
     have q122 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q120 q121
     have q123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 6 6 q40) rfl
     have q124 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q122 q123
     have q125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 12 12 q40) rfl
     have q126 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q124 q125
     have q127 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 24 1 q40) rfl
     have q128 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q126 (@RankCircuits.Cash.Proof.normAtom ℝ q22 q11) q127
     have q129 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 25 25 q40) rfl
     have q130 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q128 q129
     have q131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 50 50 q40) rfl
     have q132 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q130 q131
     have q133 := RankCircuits.Cash.Proof.preB q11 _ _ _ 100 100 q40
     have q134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q133 rfl
     have q135 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q132 q134
     have q136 := RankCircuits.Cash.Proof.preL q11 _ _ _ 200 (@RankCircuits.Cash.Proof.epsL ℝ q22 q71)
     have q137 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q136 rfl
     let q138 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q97
     have q139 := @RankCircuits.Cash.Proof.ajs ℝ q22 q138 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q140 := Grains.Proof.invert _ _ _ _ _ q135 (@RankCircuits.Cash.Proof.normAtom ℝ q22 (q12⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q91 rfl) q137 q139
     have q141 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q40 rfl
     have q142 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q22 q97) (@Eq.refl Bool true)
     have q143 := @RankCircuits.Cash.Proof.aj ℝ q22 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q138
     have q144 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q138 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q138 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q138) q141 q142 q143
     have q145 := @RankCircuits.Cash.Proof.ajs ℝ q22 q103 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q146 := @RankCircuits.Cash.Proof.cLeaf ℝ q22 q97 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q147 := @RankCircuits.Cash.Proof.left1 ℝ _ q96 q98 q138 RankCircuits.Cash.Proof.z q96 q146 (@RankCircuits.Cash.Proof.azr ℝ q22 q96)
     let q148 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q103
     have q149 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q145 q147 (@RankCircuits.Cash.Proof.aj ℝ q22 q148 q96)
     have q150 := @RankCircuits.Cash.Proof.aj ℝ q22 (RankCircuits.Cash.Proof.node q148 q96) (RankCircuits.Cash.Proof.node q111 q113)
     have q151 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q149 q150
     have q153 := Grains.Proof.pre_pos _ 57 _ (Grains.Proof.lower _ _ _ q16 q17) Grains.Proof.eps_pos
     have q154 := @RankCircuits.Cash.Proof.epsL ℝ q22 (RankCircuits.Cash.Proof.pre q9 57 RankCircuits.Cash.Proof.eps)
     have q155 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q154 rfl
     have q156 := @RankCircuits.Cash.Proof.preR ℝ _ q9 q102 RankCircuits.Cash.Proof.eps q102 57 (@RankCircuits.Cash.Proof.epsR ℝ q22 q102)
     have q157 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q156 (@Eq.refl Bool true)
     let q158 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q9 57 RankCircuits.Cash.Proof.eps)
     let q159 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q9 57 q102)
     have q160 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q155 q157 (@RankCircuits.Cash.Proof.ajs ℝ q22 q158 q159)
     have q161 := @RankCircuits.Cash.Proof.preR ℝ _ q9 q95 RankCircuits.Cash.Proof.eps q95 57 (@RankCircuits.Cash.Proof.epsR ℝ q22 q95)
     have q162 := @RankCircuits.Cash.Proof.preL ℝ _ q4 q95 (RankCircuits.Cash.Proof.pre q9 57 RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.pre q9 57 q95) 1 q161
     have q163 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q162 (@Eq.refl Bool true)
     have q164 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q160 q163 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q165 := @RankCircuits.Cash.Proof.preR ℝ _ q9 q110 RankCircuits.Cash.Proof.eps q110 57 (@RankCircuits.Cash.Proof.epsR ℝ q22 q110)
     have q166 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q165 (@Eq.refl Bool true)
     have q167 := @RankCircuits.Cash.Proof.preR ℝ _ q9 q112 RankCircuits.Cash.Proof.eps q112 57 (@RankCircuits.Cash.Proof.epsR ℝ q22 q112)
     have q168 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q167 (@Eq.refl Bool true)
     let q169 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q9 57 q110)
     let q170 := RankCircuits.Cash.Proof.pre q9 57 q112
     have q171 := @RankCircuits.Cash.Proof.aj ℝ q22 q169 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q170)
     have q172 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q166 q168 q171
     have q173 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q164 q172 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q175 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 2 1 q40) rfl
     have q176 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 1 1 q40) rfl
     have q177 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q9 _ (@RankCircuits.Cash.Proof.normAtom ℝ q22 q9)) q176
     have q178 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q177 (@RankCircuits.Cash.Proof.normAtom ℝ q22 q9) q175
     have q179 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 3 3 q40) rfl
     have q180 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q178 q179
     have q181 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 6 1 q40) rfl
     have q182 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q180 (@RankCircuits.Cash.Proof.normAtom ℝ q22 q9) q181
     have q183 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 7 7 q40) rfl
     have q184 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q182 q183
     have q185 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 14 14 q40) rfl
     have q186 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q184 q185
     have q187 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 28 28 q40) rfl
     have q188 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q186 q187
     have q189 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 56 1 q40) rfl
     have q190 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q188 (@RankCircuits.Cash.Proof.normAtom ℝ q22 q9) q189
     have q191 := RankCircuits.Cash.Proof.preL q9 _ _ _ 57 (@RankCircuits.Cash.Proof.epsL ℝ q22 q58)
     have q192 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q191 rfl
     have q193 := @RankCircuits.Cash.Proof.ajs ℝ q22 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q9 57 q58)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q194 := Grains.Proof.invert _ _ _ _ _ q190 (@RankCircuits.Cash.Proof.normAtom ℝ q22 (q10⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q153 rfl) q192 q193
     have q195 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q58 RankCircuits.Cash.Proof.eps q58 1 (@RankCircuits.Cash.Proof.epsR ℝ q22 q58)
     let q196 := RankCircuits.Cash.Proof.pre q8 1 RankCircuits.Cash.Proof.eps
     have q197 := @RankCircuits.Cash.Proof.preR ℝ _ q11 q58 q196 q66 200 q195
     have q198 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q9 _ _ _ 57 q197) rfl
     let q199 := RankCircuits.Cash.Proof.pre q11 200 q196
     have q200 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q22 q199) (@Eq.refl Bool true)
     let q201 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q199
     have q202 := @RankCircuits.Cash.Proof.ajs ℝ q22 q201 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q170)
     have q203 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q200 q198 q202
     have q204 := @RankCircuits.Cash.Proof.cLeaf ℝ q22 q170 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q205 := @RankCircuits.Cash.Proof.left1 ℝ _ q169 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q170) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q170) RankCircuits.Cash.Proof.z q169 q204 (@RankCircuits.Cash.Proof.azr ℝ q22 q169)
     have q206 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q205 (@RankCircuits.Cash.Proof.aj ℝ q22 q169 q201)
     have q207 := @RankCircuits.Cash.Proof.aj ℝ q22 (RankCircuits.Cash.Proof.node q169 q201) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 1 (RankCircuits.Cash.Proof.pre q9 57 q95)))
       (RankCircuits.Cash.Proof.node q159 q158))
     have q208 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q206 q207
     have q210 := @RankCircuits.Cash.Proof.preB ℝ _ q11 q196 RankCircuits.Cash.Proof.eps q196 200 300 (@RankCircuits.Cash.Proof.epsR ℝ q22 q196)
     have q211 := @RankCircuits.Cash.Proof.preR ℝ _ q9 q199 (RankCircuits.Cash.Proof.pre q11 300 RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.pre q11 500 q196) 57 q210
     have q212 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q211 (@Eq.refl Bool true)
     have q213 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q9 q110 _ _ 57 57 (@RankCircuits.Cash.Proof.preB ℝ _ q11 q63 _ q63 200 300
       (@RankCircuits.Cash.Proof.epsR ℝ q22 q63))) rfl
     let q214 := RankCircuits.Cash.Proof.pre q9 114 (RankCircuits.Cash.Proof.pre q11 500 q63)
     let q215 := RankCircuits.Cash.Proof.pre q9 57 (RankCircuits.Cash.Proof.pre q11 500 q196)
     have q216 := @RankCircuits.Cash.Proof.ajs ℝ q22 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q214) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q215)
     have q217 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q213 q212 q216
     have q218 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q4 _ _ _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q9 q95 _ _ 57 57
       (@RankCircuits.Cash.Proof.preB ℝ _ q11 q24 _ q24 200 300 (@RankCircuits.Cash.Proof.epsR ℝ q22 q24)))) rfl
     have q219 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q9 q102 _ _ 57 57 (@RankCircuits.Cash.Proof.preB ℝ _ q11 q51 _ q51 200 300
       (@RankCircuits.Cash.Proof.epsR ℝ q22 q51))) rfl
     have q220 := @RankCircuits.Cash.Proof.epsL ℝ q22 (RankCircuits.Cash.Proof.pre q11 300 RankCircuits.Cash.Proof.eps)
     have q221 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 57 57 q220) rfl
     let q222 := RankCircuits.Cash.Proof.pre q9 114 (RankCircuits.Cash.Proof.pre q11 500 q51)
     let q223 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q9 114 (RankCircuits.Cash.Proof.pre q11 300 RankCircuits.Cash.Proof.eps))
     have q224 := @RankCircuits.Cash.Proof.aj ℝ q22 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q222) q223
     have q225 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q219 q221 q224
     have q226 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q218 q225 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q227 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q217 q226 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q228 := Grains.Proof.pre_pos _ 300 _ q20 Grains.Proof.eps_pos
     have q229 := Grains.Proof.pre_pos _ 57 _ (Grains.Proof.lower _ _ _ q16 q17) q228
     let q231 : ℝ := Nat.cast (Fintype.card l.I)
     have q232 := @RankCircuits.Cash.Proof.normAtom ℝ q22 ((q11 ^ 300)⁻¹ :)
     let q233 := RankCircuits.Cash.Proof.pre (q11 ^ 300)⁻¹ 1 RankCircuits.Cash.Proof.eps
     have q234 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q22 q233) (@Eq.refl Bool true)
     have q235 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q22) q232 q234
     have q236 := RankCircuits.Cash.Proof.preL q231 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q22 q233)
     have q237 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q236 (@Eq.refl Bool true)
     have q238 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q22 q231) q235 q237
     have q239 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ q7 _ q64 q67 _ (@RankCircuits.Cash.Proof.normAtom ℝ q22 q7) (@RankCircuits.Cash.Proof.normMul ℝ _ q8 _ _ _ q67
       (@RankCircuits.Cash.Proof.normAtom ℝ q22 q8) (@RankCircuits.Cash.Proof.invOther ℝ _ q10 q10 _ _ q190 q190 (@RankCircuits.Cash.Proof.normAtom ℝ q22 (q10⁻¹))) q60) (@RankCircuits.Cash.Proof.aj ℝ q22 q64 q67)) q238
       (@RankCircuits.Cash.Proof.left0 ℝ _ q64 q67 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q64 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q67))
     have q240 := @RankCircuits.Cash.Proof.preL ℝ _ q4 RankCircuits.Cash.Proof.eps q27 q27 1 (@RankCircuits.Cash.Proof.epsL ℝ q22 q27)
     have q241 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q240 (@Eq.refl Bool true)
     have q242 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q22 q4) (@RankCircuits.Cash.Proof.normAtom ℝ q22 q23) q241
     have q243 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q22 q3) q242 (@RankCircuits.Cash.Proof.aj ℝ _ q52 _)
     have q244 := @RankCircuits.Cash.Proof.cLeaf ℝ q22 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q245 := @RankCircuits.Cash.Proof.cLeaf ℝ q22 (RankCircuits.Cash.Proof.pre q4 1 q27) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q246 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q244 q245 q45
     have q247 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q239 (RankCircuits.Cash.Proof.normNeg _ _ _ q243 q246) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q248 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q247 c
     have q249 := RankCircuits.Cash.Proof.preR q11 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ q22 q63)
     have q250 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q249 rfl
     let q251 := RankCircuits.Cash.Proof.pre q231 1 q233
     have q252 := RankCircuits.Cash.Proof.preR q11 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ q22 q251)
     have q253 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q252 (@Eq.refl Bool true)
     let q254 := RankCircuits.Cash.Proof.pre q11 300 q63
     let q255 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q254
     let q256 := RankCircuits.Cash.Proof.pre q11 300 q251
     let q257 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q256
     have q258 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q250 q253 (@RankCircuits.Cash.Proof.ajs ℝ q22 q255 q257)
     have q259 := RankCircuits.Cash.Proof.preR q11 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ q22 q66)
     have q260 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q259 rfl
     let q261 := RankCircuits.Cash.Proof.node q257 q255
     let q262 := RankCircuits.Cash.Proof.pre q11 300 q66
     let q263 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q262
     have q264 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q258 q260 (@RankCircuits.Cash.Proof.aj ℝ q22 q261 q263)
     have q265 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q4 _ _ _ 1 q34) rfl
     let q266 := RankCircuits.Cash.Proof.node q261 q263
     let q267 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 1 q35)
     have q268 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q264 q265 (@RankCircuits.Cash.Proof.aj ℝ q22 q266 q267)
     have q269 := RankCircuits.Cash.Proof.preR q11 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ q22 q51)
     have q270 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q269 rfl
     let q271 := RankCircuits.Cash.Proof.pre q11 300 q51
     let q272 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q271
     have q273 := @RankCircuits.Cash.Proof.aj ℝ q22 q272 (RankCircuits.Cash.Proof.node q266 q267)
     have q274 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q270 q268 q273
     have q275 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q248 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q228 rfl) q274
     have q276 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 4 4 q40) rfl
     have q277 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 2 2 q40) rfl
     have q278 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q119 q277
     have q279 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q278 q276
     have q280 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 8 1 q40) rfl
     have q281 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q279 (@RankCircuits.Cash.Proof.normAtom ℝ q22 q11) q280
     have q282 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 9 9 q40) rfl
     have q283 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q281 q282
     have q284 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 18 18 q40) rfl
     have q285 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q283 q284
     have q286 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 36 1 q40) rfl
     have q287 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q285 (@RankCircuits.Cash.Proof.normAtom ℝ q22 q11) q286
     have q288 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 37 37 q40) rfl
     have q289 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q287 q288
     have q290 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 74 1 q40) rfl
     have q291 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q289 (@RankCircuits.Cash.Proof.normAtom ℝ q22 q11) q290
     have q292 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 75 75 q40) rfl
     have q293 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q291 q292
     have q294 := RankCircuits.Cash.Proof.preB q11 _ _ _ 150 150 q40
     have q295 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q294 rfl
     have q296 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q293 q295
     have q297 := RankCircuits.Cash.Proof.preL q11 _ _ _ 300 (@RankCircuits.Cash.Proof.epsL ℝ q22 q233)
     have q298 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q297 rfl
     have q299 := @RankCircuits.Cash.Proof.ajs ℝ q22 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q11 300 q233)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q300 := Grains.Proof.invert _ _ _ _ _ q296 q232 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q228 rfl) q298 q299
     let q301 := RankCircuits.Cash.Proof.pre q231 1 RankCircuits.Cash.Proof.eps
     have q302 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q22 q301) rfl
     have q303 := @RankCircuits.Cash.Proof.preR ℝ _ q231 q233 RankCircuits.Cash.Proof.eps q233 1 (@RankCircuits.Cash.Proof.epsR ℝ q22 q233)
     have q304 := @RankCircuits.Cash.Proof.preL ℝ _ q11 q233 q301 q251 300 q303
     have q305 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q304 (@Eq.refl Bool true)
     have q306 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q302 q305 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q307 := @RankCircuits.Cash.Proof.cLeaf ℝ q22 q256 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q308 := @RankCircuits.Cash.Proof.left0 ℝ _ q257 q255 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q256) RankCircuits.Cash.Proof.z q255 q307 (@RankCircuits.Cash.Proof.azl ℝ q22 q255)
     have q309 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q308 (@RankCircuits.Cash.Proof.aj ℝ q22 q255 q263)
     let q310 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q301
     let q311 := RankCircuits.Cash.Proof.node q255 q263
     let q312 := RankCircuits.Cash.Proof.node q310 q267
     have q313 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q309 (@RankCircuits.Cash.Proof.ajs ℝ q22 q267 q310) (@RankCircuits.Cash.Proof.aj ℝ q22 q311 q312)
     have q314 := @RankCircuits.Cash.Proof.aj ℝ q22 q272 (RankCircuits.Cash.Proof.node q311 q312)
     have q315 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q313 q314
     have q316 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q275 (RankCircuits.Cash.Proof.heqMul _ _ _ q300 q306) q315
     have q317 := @RankCircuits.Cash.Proof.preR ℝ _ q9 q254 RankCircuits.Cash.Proof.eps q254 57 (@RankCircuits.Cash.Proof.epsR ℝ q22 q254)
     have q318 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q317 (@Eq.refl Bool true)
     have q319 := @RankCircuits.Cash.Proof.preR ℝ _ q9 q262 RankCircuits.Cash.Proof.eps q262 57 (@RankCircuits.Cash.Proof.epsR ℝ q22 q262)
     have q320 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q319 (@Eq.refl Bool true)
     let q321 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q9 57 q254)
     let q322 := RankCircuits.Cash.Proof.pre q9 57 q262
     let q323 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q322
     have q324 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q318 q320 (@RankCircuits.Cash.Proof.aj ℝ q22 q321 q323)
     have q325 := @RankCircuits.Cash.Proof.preR ℝ _ q9 q35 RankCircuits.Cash.Proof.eps q35 57 (@RankCircuits.Cash.Proof.epsR ℝ q22 q35)
     have q326 := @RankCircuits.Cash.Proof.preL ℝ _ q4 q35 (RankCircuits.Cash.Proof.pre q9 57 RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.pre q9 57 q35) 1 q325
     have q327 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q326 (@Eq.refl Bool true)
     have q328 := RankCircuits.Cash.Proof.preR q9 _ _ _ 57 (@RankCircuits.Cash.Proof.epsR ℝ q22 q301)
     have q329 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q328 rfl
     let q330 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q9 57 q301)
     let q331 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 1 (RankCircuits.Cash.Proof.pre q9 57 q35))
     have q332 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q329 q327 (@RankCircuits.Cash.Proof.aj ℝ q22 q330 q331)
     have q333 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q324 q332 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q334 := @RankCircuits.Cash.Proof.preR ℝ _ q9 q271 RankCircuits.Cash.Proof.eps q271 57 (@RankCircuits.Cash.Proof.epsR ℝ q22 q271)
     have q335 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q334 (@Eq.refl Bool true)
     let q336 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q9 57 q271)
     have q337 := @RankCircuits.Cash.Proof.ajs ℝ q22 q336 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q321 q323) (RankCircuits.Cash.Proof.node q330 q331))
     have q338 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q335 q333 q337
     have q339 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q316 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q153 rfl) q338
     let q340 := RankCircuits.Cash.Proof.pre q11 300 q196
     have q341 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q22 q340) (@Eq.refl Bool true)
     have q342 := RankCircuits.Cash.Proof.preL q9 _ _ _ 57 (RankCircuits.Cash.Proof.preR q11 _ _ _ 300 q195)
     have q343 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q342 rfl
     let q344 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q340
     have q345 := @RankCircuits.Cash.Proof.ajs ℝ q22 q344 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q322)
     have q346 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q341 q343 q345
     have q347 := @RankCircuits.Cash.Proof.cLeaf ℝ q22 q322 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q348 := @RankCircuits.Cash.Proof.left1 ℝ _ q321 q323 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q322) RankCircuits.Cash.Proof.z q321 q347 (@RankCircuits.Cash.Proof.azr ℝ q22 q321)
     let q349 := RankCircuits.Cash.Proof.node q331 q344
     have q350 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q22 q331 q344) (@RankCircuits.Cash.Proof.aj ℝ q22 q330 q349)
     let q351 := RankCircuits.Cash.Proof.node q330 q349
     have q352 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q348 q350 (@RankCircuits.Cash.Proof.aj ℝ q22 q321 q351)
     have q353 := @RankCircuits.Cash.Proof.aj ℝ q22 (RankCircuits.Cash.Proof.node q321 q351) q336
     have q354 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q352 q353
     have q355 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q339 (RankCircuits.Cash.Proof.heqMul _ _ _ q194 q346) q354
     have q356 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q4 _ _ _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q9 q35 _ _ 57 57
       (@RankCircuits.Cash.Proof.preB ℝ _ q11 q27 _ q27 300 200 (@RankCircuits.Cash.Proof.epsR ℝ q22 q27)))) rfl
     have q357 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q9 q340 _ _ 57 (@RankCircuits.Cash.Proof.preB ℝ _ q11 q196 _ q196 300 200
       (@RankCircuits.Cash.Proof.epsR ℝ q22 q196))) rfl
     let q358 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 1 (RankCircuits.Cash.Proof.pre q9 114 (RankCircuits.Cash.Proof.pre q11 500 q27)))
     let q359 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q215
     have q360 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q356 q357 (@RankCircuits.Cash.Proof.aj ℝ q22 q358 q359)
     have q361 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q9 q301 _ _ 57 57 (@RankCircuits.Cash.Proof.preR ℝ _ q11 q301 _ q301 200
       (@RankCircuits.Cash.Proof.epsR ℝ q22 q301))) rfl
     let q362 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q9 114 (RankCircuits.Cash.Proof.pre q11 200 q301))
     let q363 := RankCircuits.Cash.Proof.node q358 q359
     have q364 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q361 q360 (@RankCircuits.Cash.Proof.aj ℝ q22 q362 q363)
     have q365 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q9 q254 _ _ 57 57 (@RankCircuits.Cash.Proof.preB ℝ _ q11 q63 _ q63 300 200
       (@RankCircuits.Cash.Proof.epsR ℝ q22 q63))) rfl
     let q366 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q214
     let q367 := RankCircuits.Cash.Proof.node q362 q363
     have q368 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q365 q364 (@RankCircuits.Cash.Proof.ajs ℝ q22 q366 q367)
     have q369 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q9 q271 _ _ 57 57 (@RankCircuits.Cash.Proof.preB ℝ _ q11 q51 _ q51 300 200
       (@RankCircuits.Cash.Proof.epsR ℝ q22 q51))) rfl
     have q370 := @RankCircuits.Cash.Proof.ajs ℝ q22 (RankCircuits.Cash.Proof.node q367 q366) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q222)
     have q371 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q368 q369 q370
     have q372 := Grains.Proof.pre_pos _ 57 _ (Grains.Proof.lower _ _ _ q16 q17) q91
     have q373 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q355 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q372 rfl) q371
     have q374 := @RankCircuits.Cash.Proof.cLeaf ℝ q22 q214 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q375 := @RankCircuits.Cash.Proof.cLeaf ℝ q22 q215 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q376 := @RankCircuits.Cash.Proof.right1 ℝ _ q358 q359 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q215) RankCircuits.Cash.Proof.z q358 q375 (@RankCircuits.Cash.Proof.azr ℝ q22 q358)
     have q377 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q376 (@RankCircuits.Cash.Proof.aj ℝ q22 q362 q358)
     let q378 := RankCircuits.Cash.Proof.node q362 q358
     have q379 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q377 q374 (@RankCircuits.Cash.Proof.azr ℝ q22 q378)
     have q380 := @RankCircuits.Cash.Proof.cLeaf ℝ q22 q222 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q381 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q222) q223 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q222) RankCircuits.Cash.Proof.z q223 q380 (@RankCircuits.Cash.Proof.azl ℝ q22 q223)
     let q382 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 1 (RankCircuits.Cash.Proof.pre q9 114 (RankCircuits.Cash.Proof.pre q11 500 q24)))
     have q383 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q381 (@RankCircuits.Cash.Proof.aj ℝ q22 q382 q223)
     have q384 := @RankCircuits.Cash.Proof.aj ℝ q22 (RankCircuits.Cash.Proof.node q382 q223) q378
     have q385 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q383 q379 q384
     have q387 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q4 _ _ _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ q9 _ _ _ 114 (@RankCircuits.Cash.Proof.preB ℝ _ q11 _ q24 q24 200 300
       (@RankCircuits.Cash.Proof.epsL ℝ q22 q24)))) rfl
     have q388 := RankCircuits.Cash.Proof.preB q11 _ _ _ 200 100 q40
     have q389 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q9 _ _ _ 114 q388) rfl
     have q390 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q389 q387 (@RankCircuits.Cash.Proof.ajs ℝ q22 q223 q382)
     have q391 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q4 _ q35 _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ q9 _ q35 _ 114
       (@RankCircuits.Cash.Proof.preB ℝ _ q11 _ q27 q27 200 300 (@RankCircuits.Cash.Proof.epsL ℝ q22 q27)))) rfl
     have q392 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q9 _ q301 _ 114 (@RankCircuits.Cash.Proof.preL ℝ _ q11 _ q301 q301 200
       (@RankCircuits.Cash.Proof.epsL ℝ q22 q301))) rfl
     have q393 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q392 q391 (@RankCircuits.Cash.Proof.aj ℝ q22 q362 q358)
     have q394 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q390 q393 q384
     have q395 := Grains.Proof.pre_pos _ 114 _ (Grains.Proof.lower _ _ _ q16 q17) q91
     have q398 := @RankCircuits.Cash.Rules.castNatPow ℝ q22 (Scale.T P.s) 40
     have q399 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 5 5 q40) rfl
     have q400 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 4 1 q40) rfl
     have q401 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q278 (@RankCircuits.Cash.Proof.normAtom ℝ q22 q11) q400
     have q402 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q401 q399
     have q403 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 10 10 q40) rfl
     have q404 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q402 q403
     have q405 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 20 20 q40) rfl
     have q406 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q404 q405
     have q407 := @RankCircuits.Cash.Proof.cLeaf ℝ q22 q301 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q408 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q22 q231) q407
     have q409 := @RankCircuits.Cash.Proof.aj ℝ q22 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q11 40 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q301)
     have q410 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q398 q406) q408 q409
     have q411 := @RankCircuits.Cash.Proof.sendCmp ℝ q22 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Fintype.card l.I) (Scale.T P.s ^ 40 :) count
     have q412 := RankCircuits.Cash.Proof.certify _ _ _ _ q410 q411
     have q414 := @RankCircuits.Cash.Proof.epsR ℝ q22 (RankCircuits.Cash.Proof.pre q11 40 RankCircuits.Cash.Proof.eps)
     have q415 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q414 rfl
     have q416 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 40 60 q40) rfl
     have q417 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q415 q416 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q419 := Grains.Proof.step _ _ _ q19 (@Grains.Proof.head _ q11 1000000 _ (@Grains.Proof.tail q9 _ 64 _ q18)) 0 60 _ 60 _ _ (Grains.Proof.nil q11) rfl
     let q420 := RankCircuits.Cash.Proof.pre q11 60 RankCircuits.Cash.Proof.eps
     have q421 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q16 q17) (Grains.Proof.head _ _ _ _ q18) 0 0 _ 60000000 RankCircuits.Cash.Proof.eps q420 q419 rfl
     have q422 := Grains.Proof.step _ _ _ q16 q17 0 0 _ 3840000000 RankCircuits.Cash.Proof.eps q420 q421 rfl
     have q423 := Grains.Proof.step _ _ _ q15 (@Grains.Proof.head _ q4 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 122880000000 RankCircuits.Cash.Proof.eps q420 q422 rfl
     have q424 := Grains.Proof.step _ _ _ q14 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 3932160000000 RankCircuits.Cash.Proof.eps q420 q423 rfl
     have q425 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q13 0 0 _ 3932160000000 RankCircuits.Cash.Proof.eps q420 q424 rfl
     let q426 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q420
     have q427 := Grains.Proof.repay 1000000 3932160000000 13 RankCircuits.Cash.Proof.eps q420 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
       ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q426) (Grains.Proof.b_one 1000000 rfl) q425 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q428 := @RankCircuits.Cash.Proof.hpos ℝ q22 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
     have q429 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨0, 1, 0⟩) q40 rfl
     have q430 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q22 q420) rfl
     have q431 := @RankCircuits.Cash.Proof.aj ℝ q22 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
       ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q420)
     have q432 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q429 q430 q431
     have q433 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q427 q428 q432
     have q434 := Grains.Proof.pre_pos _ 60 _ q20 Grains.Proof.eps_pos
     have q435 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q434 rfl
     have q436 := @RankCircuits.Cash.Proof.aj ℝ q22 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q426
     have q437 := @RankCircuits.Cash.Proof.aLeaf ℝ q22 q420 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
     have q438 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q437 q436
     have q439 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q433 q435 q438
     have q441 := fun (q1 : (¬q2 + q3 + (q4 - Nat.cast 0 * Nat.cast P.s.l ^ 2) * q6 ≤ q2 + q7 + q8 / q10 + 1 / q12 :)) => have q90 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q89
       (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q116 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q90 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q91 rfl) q115 :);
       have q152 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q116 (RankCircuits.Cash.Proof.heqMul _ _ _ q140 q144) q151 :); have q174 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q152
       (Grains.Proof.pos (⟨1, 0, 0⟩) _ q153 rfl) q173 :); have q209 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q174 (RankCircuits.Cash.Proof.heqMul _ _ _ q194 q203) q208 :);
       have q230 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q209 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q229 rfl) q227 :);
       have q386 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q230 q373 q385 :); have q396 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos
       (⟨1, 0, 0⟩) _ q395 rfl) q386 q394 :); have q397 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q39 q396 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q312 _ q310 _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.right1 ℝ _ q310 q267 _ _ q310 (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
       (@RankCircuits.Cash.Proof.azr ℝ _ q310)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q310)) :); have q413 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q397 q412 (@RankCircuits.Cash.Proof.both ℝ _ _ q310 _ _ _ _ _
       (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) q407 (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q418 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q21 rfl) q413 q417 :);
       have q440 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q418 q439 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q426 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q420 _ _ (@Eq.refl Bool true)) q45) :); (RankCircuits.Cash.Proof.hfalse q440 :)
     exact Classical.byContradiction q441)

end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
