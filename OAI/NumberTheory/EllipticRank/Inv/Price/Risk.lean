-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.API.Fusion
public import OAI.NumberTheory.EllipticRank.Inv.API.Empty
public import OAI.NumberTheory.EllipticRank.Inv.Price.Discrepancy

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
open OAI.NumberTheory.RankCircuits.Flow

open Gems

variable {P : Palette} {E : P.Extra} {w : P.Wallet}

variable {α : Shape P.g} {ι : Type} [Fintype ι]

/-- Exposure of a reference split, before projection credit. See `Execution.delta`. -/
def risk (w : P.Wallet) {K I : Shape P.g} (b : Bundle P.W (K.prod I))
    (k : Bundle P.W K) (i : Bundle P.W I) :=
  2 * w.q.minusK b k + 2 * w.wire b i - wr b - wr k - wr i

/-- Discrepancy growth through one split is bounded by risk on reference bundles,
less twice reference input projection price in alternative wallet, plus errors. -/
theorem Execution.delta {K I : Shape P.g} {a b : Bundle P.W (K.prod I)}
    {k : Bundle P.W K} {i : Bundle P.W I} {w' alt : P.Wallet} {s : P.Stamp}
    (e : w.Execution a b k i w' alt s) :
    w'.delta (s.one _) (k.prod i) ≤
      w.delta a b + (w.risk b k i - 2 * alt.q.proj b) +
      (P.s.G : ℝ)^2 * (we a + we b + we (k.prod i) + P.s.fee (K.prod I).vol) := by
  unfold Wallet.delta risk
  rw [wr_one,we_one,wr_prod,we_prod]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Db.diff w'.q (Stamp.one s (Shape.prod K I)) (Bundle.prod k i)
   let q3 := we a + we b
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q5 : ℝ := Nat.cast P.s.G
   let q6 := Shape.vol (Shape.prod K I)
   let q7 := Scale.fee P.s q6
   let q8 := q5 ^ 2 * (q3 + (we k + we i) + q7)
   let q9 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q10 := @RankCircuits.Cash.Proof.azl ℝ q9 RankCircuits.Cash.Proof.z
   have q11 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q9) q10
   let q12 := RankCircuits.Cash.Proof.pre (we a) 1 RankCircuits.Cash.Proof.eps
   let q13 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q12
   have q14 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q9 (we a)) q11 (@RankCircuits.Cash.Proof.azr ℝ q9 q13)
   have q15 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q14 (@we_nn P (Shape.prod K I) a)
   have q16 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q17 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q16
   have q18 := Grains.Proof.lower _ _ _ q17 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q19 := Grains.Proof.lower _ _ _ q18 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q20 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q21 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q22 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q19 q20) (Grains.Proof.head _ _ _ _ q21)
   have q23 := Grains.Proof.lower _ _ _ q22 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail q5 _ 64 _ q21))
   have q24 := Grains.Proof.lower _ _ _ q23 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail q5 _ 64 _ q21)))
   have q25 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail q5 _ 64 _ q21)))
   have q26 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail q5 _ 64 _ q21)))
   let q27 := Scale.H P.s
   have q28 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q24 q25) (Grains.Proof.head _ _ _ _ q26) 1 1 _ 0 _ _ (Grains.Proof.nil q27) rfl
   let q29 := RankCircuits.Cash.Proof.pre q27 1 RankCircuits.Cash.Proof.eps
   have q30 := Grains.Proof.step _ _ _ q24 q25 0 0 _ 0 q29 q29 q28 rfl
   have q31 := Grains.Proof.step _ _ _ q23 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail q5 _ 64 _ q21))) 0 0 _ 0 q29 q29 q30 rfl
   have q32 := Grains.Proof.step _ _ _ q22 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail q5 _ 64 _ q21)) 0 0 _ 0 q29 q29 q31 rfl
   have q33 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q19 q20) (Grains.Proof.head _ _ _ _ q21) 0 0 _ 0 q29 q29 q32 rfl
   have q34 := Grains.Proof.step _ _ _ q19 q20 0 1 _ 1 q29 q29 q33 rfl
   let q35 := RankCircuits.Cash.Proof.pre q5 1 q29
   have q36 := Grains.Proof.step _ _ _ q18 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 32 q29 q35 q34 rfl
   have q37 := Grains.Proof.step _ _ _ q17 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 1024 q29 q35 q36 rfl
   have q38 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 1024 q29 q35 q37 rfl
   let q39 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q35
   let q40 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q29
   have q41 := Grains.Proof.repay 1000000 1024 13 q29 q35 (RankCircuits.Cash.Proof.node q39 q40) (Grains.Proof.b_one 1000000 rfl) q38 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q42 := @RankCircuits.Cash.Proof.hpos ℝ q9 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (@RankCircuits.Cash.Proof.epsR ℝ q9 q35) rfl
   have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q9 q29) rfl
   have q45 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q35) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q29)
   have q46 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q43 q44 q45
   have q47 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q41 q42 q46
   have q48 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q24 q25) (Grains.Proof.head _ _ _ _ q26)
   have q49 := Grains.Proof.pre_pos _ 1 _ q48 Grains.Proof.eps_pos
   have q50 := Grains.Proof.pre_pos _ 1 _ (Grains.Proof.lower _ _ _ q19 q20) q49
   have q51 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q50 rfl
   have q52 := @RankCircuits.Cash.Proof.aLeaf ℝ q9 q35 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q53 := @RankCircuits.Cash.Proof.aj ℝ q9 q39 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q29)
   have q54 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q47 q51 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q52 q53)
   have q55 := RankCircuits.Cash.Proof.preR q27 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q12)
   have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q5 _ _ _ 1 q55) (@Eq.refl Bool true)
   have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q55 rfl
   let q58 := RankCircuits.Cash.Proof.pre q27 1 q12
   let q59 := RankCircuits.Cash.Proof.pre q5 1 q58
   have q60 := @RankCircuits.Cash.Proof.ajs ℝ q9 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q59) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q58)
   have q61 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q56 q57 q60
   have q62 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q15 q54 q61
   have q63 := Grains.Proof.pre_pos _ 1 _ (Grains.Proof.lower _ _ _ q19 q20) Grains.Proof.eps_pos
   let q64 := RankCircuits.Cash.Proof.pre (we k) 1 RankCircuits.Cash.Proof.eps
   have q65 := @RankCircuits.Cash.Proof.azr ℝ q9 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q64)
   have q66 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q9 (we k)) q11 q65
   have q67 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q66 (@we_nn P K k)
   have q68 := Grains.Proof.step _ _ _ q19 q20 1 2 _ 1 q29 q29 q33 rfl
   let q69 := RankCircuits.Cash.Proof.pre q5 2 q29
   have q70 := Grains.Proof.step _ _ _ q18 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 32 q35 q69 q68 rfl
   have q71 := Grains.Proof.step _ _ _ q17 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 1024 q35 q69 q70 rfl
   have q72 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q16 0 0 _ 1024 q35 q69 q71 rfl
   let q73 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q69
   have q74 := Grains.Proof.repay 1000000 1024 13 q35 q69 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q35) q73)
     (Grains.Proof.b_one 1000000 rfl) q72 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q9 q35) rfl
   have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (@RankCircuits.Cash.Proof.epsR ℝ q9 q69) rfl
   let q77 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q35
   have q78 := @RankCircuits.Cash.Proof.aj ℝ q9 q77 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q69)
   have q79 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q75 q76 q78
   have q80 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q74 q42 q79
   have q81 := Grains.Proof.step _ _ _ q19 q20 0 2 _ 2 q29 q29 q33 rfl
   have q82 := Grains.Proof.step _ _ _ q18 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 64 q29 q69 q81 rfl
   have q83 := Grains.Proof.step _ _ _ q17 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 2048 q29 q69 q82 rfl
   have q84 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q16 0 0 _ 2048 q29 q69 q83 rfl
   have q85 := Grains.Proof.repay 1000000 2048 13 q29 q69 (RankCircuits.Cash.Proof.node q40 q73) (Grains.Proof.b_one 1000000 rfl) q84 rfl (@RankCircuits.Cash.Proof.aj ℝ q9 q40 q73)
   have q86 := @RankCircuits.Cash.Proof.hpos ℝ q9 (⟨1, 0, 99999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 99999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 10, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q9 q29) rfl
   have q88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 99999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 99999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (@RankCircuits.Cash.Proof.epsR ℝ q9 q69) rfl
   let q89 := RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ q29
   have q90 := @RankCircuits.Cash.Proof.aj ℝ q9 q89 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 99999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q69)
   have q91 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q87 q88 q90
   have q92 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q85 q86 q91
   have q93 := @RankCircuits.Cash.Proof.aLeaf ℝ q9 q69 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 99999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨3, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   let q94 := RankCircuits.Cash.Proof.leaf ⟨3, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q69
   have q95 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q93 (@RankCircuits.Cash.Proof.aj ℝ q9 q89 q94)
   have q96 := @RankCircuits.Cash.Proof.aj ℝ q9 q77 (RankCircuits.Cash.Proof.node q89 q94)
   have q97 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q80 q92 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q95 q96)
   have q98 := Grains.Proof.pre_pos _ 2 _ (Grains.Proof.lower _ _ _ q19 q20) q49
   have q99 := Grains.Proof.pos (⟨249999999999999999999999999999999999999999999999999999999999999999999999999997, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q98 rfl
   have q100 := @RankCircuits.Cash.Proof.aLeaf ℝ q9 q69 (⟨3, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨249999999999999999999999999999999999999999999999999999999999999999999999999997, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q101 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q100 (@RankCircuits.Cash.Proof.aj ℝ q9 q89 q73)
   have q102 := @RankCircuits.Cash.Proof.aj ℝ q9 q77 (RankCircuits.Cash.Proof.node q89 q73)
   have q103 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q101 q102
   have q104 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q97 q99 q103
   have q105 := RankCircuits.Cash.Proof.preR q27 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q64)
   have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (RankCircuits.Cash.Proof.preR q5 _ _ _ 1 q105) (@Eq.refl Bool true)
   have q107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) (⟨0, 10, 0⟩) q105 rfl
   have q108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q5 q64 q29 _ 2 q105) rfl
   let q109 := RankCircuits.Cash.Proof.pre q27 1 q64
   let q110 := RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ q109
   let q111 := RankCircuits.Cash.Proof.pre q5 2 q109
   let q112 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q111
   have q113 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q107 q108 (@RankCircuits.Cash.Proof.aj ℝ q9 q110 q112)
   let q114 := RankCircuits.Cash.Proof.pre q5 1 q109
   have q115 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q114) (RankCircuits.Cash.Proof.node q110 q112)
   have q116 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q106 q113 q115
   have q117 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q67 q104 q116
   have q118 := Grains.Proof.pre_pos _ 63 _ (Grains.Proof.lower _ _ _ q19 q20) Grains.Proof.eps_pos
   have q119 := @RankCircuits.Cash.Proof.hpos ℝ q9 (⟨3, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨3, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q9 q35) rfl
   have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨3, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 12, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q9 q29) rfl
   have q122 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.leaf ⟨3, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q35) (RankCircuits.Cash.Proof.leaf ⟨0, 12, 0⟩ q29)
   have q123 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q120 q121 q122
   have q124 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q41 q119 q123
   have q125 := Grains.Proof.pos (⟨249999999999999999999999999999999999999999999999999999999999999999999999999997, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q50 rfl
   have q126 := @RankCircuits.Cash.Proof.aLeaf ℝ q9 q35 (⟨3, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨249999999999999999999999999999999999999999999999999999999999999999999999999997, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q127 := @RankCircuits.Cash.Proof.aj ℝ q9 q39 (RankCircuits.Cash.Proof.leaf ⟨0, 12, 0⟩ q29)
   have q128 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q126 q127
   have q129 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q124 q125 q128
   let q130 := RankCircuits.Cash.Proof.pre q6 1 RankCircuits.Cash.Proof.eps
   have q131 := RankCircuits.Cash.Proof.preR q27 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q130)
   have q132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q5 _ _ _ 1 q131) (@Eq.refl Bool true)
   have q133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 12, 0⟩) (⟨0, 12, 0⟩) q131 rfl
   let q134 := RankCircuits.Cash.Proof.pre q27 1 q130
   let q135 := RankCircuits.Cash.Proof.pre q5 1 q134
   let q136 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q135
   have q137 := @RankCircuits.Cash.Proof.ajs ℝ q9 q136 (RankCircuits.Cash.Proof.leaf ⟨0, 12, 0⟩ q134)
   have q138 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q132 q133 q137
   have q139 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q6 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q6) q11 (@RankCircuits.Cash.Proof.azr ℝ _ _))
     (@Shape.vol_nonneg P.g (Shape.prod K I))
   have q140 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q139 q129 q138
   let q141 := RankCircuits.Cash.Proof.pre (we b) 1 RankCircuits.Cash.Proof.eps
   let q142 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q141
   have q143 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q9 (we b)) q11 (@RankCircuits.Cash.Proof.azr ℝ q9 q142)
   have q144 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q143 (@we_nn P (Shape.prod K I) b)
   have q145 := Grains.Proof.step _ _ _ q19 q20 64 65 _ 1 q29 q29 q33 rfl
   let q146 := RankCircuits.Cash.Proof.pre q5 64 q29
   let q147 := RankCircuits.Cash.Proof.pre q5 65 q29
   have q148 := Grains.Proof.step _ _ _ q18 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 32 q146 q147 q145 rfl
   have q149 := Grains.Proof.step _ _ _ q17 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 1024 q146 q147 q148 rfl
   have q150 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q16 0 0 _ 1024 q146 q147 q149 rfl
   let q151 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q147
   have q152 := Grains.Proof.repay 1000000 1024 13 q146 q147 (RankCircuits.Cash.Proof.node q151 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q146))
     (Grains.Proof.b_one 1000000 rfl) q150 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q153 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q9 q147) rfl
   have q154 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q9 q146) rfl
   let q155 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q147
   let q156 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q146
   have q157 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q153 q154 (@RankCircuits.Cash.Proof.aj ℝ q9 q155 q156)
   have q158 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q152 q42 q157
   have q159 := Grains.Proof.pre_pos _ 63 _ (Grains.Proof.lower _ _ _ q19 q20) q49
   let q160 := RankCircuits.Cash.Proof.pre q5 63 q29
   let q161 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q160
   have q162 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.node q155 q161) q156
   have q163 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q9 q155 q161) q162
   have q164 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q158 (Grains.Proof.pos (⟨10, 0, 0⟩) _ q159 rfl) q163
   have q165 := Grains.Proof.pre_pos _ 65 _ (Grains.Proof.lower _ _ _ q19 q20) q49
   have q166 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q165 rfl
   have q167 := @RankCircuits.Cash.Proof.aLeaf ℝ q9 q147 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q168 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q167 (@RankCircuits.Cash.Proof.aj ℝ q9 q151 q161)
   have q169 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.node q151 q161) q156
   have q170 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q168 q169
   have q171 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q164 q166 q170
   have q172 := RankCircuits.Cash.Proof.preR q27 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q141)
   have q173 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q5 _ _ _ 65 q172) (@Eq.refl Bool true)
   have q174 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q5 q141 q29 _ 63 q172) rfl
   let q175 := RankCircuits.Cash.Proof.pre q27 1 q141
   let q176 := RankCircuits.Cash.Proof.pre q5 65 q175
   let q177 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q176
   let q178 := RankCircuits.Cash.Proof.pre q5 63 q175
   let q179 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q178
   have q180 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q173 q174 (@RankCircuits.Cash.Proof.ajs ℝ q9 q177 q179)
   have q181 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (RankCircuits.Cash.Proof.preR q5 _ _ _ 64 q172) rfl
   let q182 := RankCircuits.Cash.Proof.pre q5 64 q175
   have q183 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.node q179 q177) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q182)
   have q184 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q180 q181 q183
   have q185 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q144 q171 q184
   let q186 := RankCircuits.Cash.Proof.pre (we i) 1 RankCircuits.Cash.Proof.eps
   have q187 := @RankCircuits.Cash.Proof.azr ℝ q9 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q186)
   have q188 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q9 (we i)) q11 q187
   have q189 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q188 (@we_nn P I i)
   have q190 := Grains.Proof.step _ _ _ q19 q20 63 65 _ 2 q29 q29 q33 rfl
   have q191 := Grains.Proof.step _ _ _ q18 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 64 q160 q147 q190 rfl
   have q192 := Grains.Proof.step _ _ _ q17 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 2048 q160 q147 q191 rfl
   have q193 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q16 0 0 _ 2048 q160 q147 q192 rfl
   have q194 := Grains.Proof.repay 1000000 2048 13 q160 q147 (RankCircuits.Cash.Proof.node q151 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q160))
     (Grains.Proof.b_one 1000000 rfl) q193 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ q151)
   have q195 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 99999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 99999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (@RankCircuits.Cash.Proof.epsR ℝ q9 q147) rfl
   have q196 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 99999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 10, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q9 q160) rfl
   let q197 := RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ q160
   have q198 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 99999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q147) q197
   have q199 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q195 q196 q198
   have q200 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q194 q86 q199
   have q201 := @RankCircuits.Cash.Proof.aLeaf ℝ q9 q147 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 99999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨3, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   let q202 := RankCircuits.Cash.Proof.leaf ⟨3, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q147
   have q203 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q201 (@RankCircuits.Cash.Proof.aj ℝ q9 q202 q197)
   have q204 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.node q202 q197) q156
   have q205 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q203 q204
   have q206 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q158 q200 q205
   have q207 := Grains.Proof.pos (⟨249999999999999999999999999999999999999999999999999999999999999999999999999997, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q165 rfl
   have q208 := @RankCircuits.Cash.Proof.aLeaf ℝ q9 q147 (⟨3, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨249999999999999999999999999999999999999999999999999999999999999999999999999997, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q209 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q208 (@RankCircuits.Cash.Proof.aj ℝ q9 q151 q197)
   have q210 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.node q151 q197) q156
   have q211 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q209 q210
   have q212 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q206 q207 q211
   have q213 := RankCircuits.Cash.Proof.preR q27 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q186)
   have q214 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q5 _ _ _ 65 q213) (@Eq.refl Bool true)
   have q215 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) (⟨0, 10, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q5 q186 q29 _ 63 q213) rfl
   let q216 := RankCircuits.Cash.Proof.pre q27 1 q186
   let q217 := RankCircuits.Cash.Proof.pre q5 65 q216
   let q218 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q217
   let q219 := RankCircuits.Cash.Proof.pre q5 63 q216
   let q220 := RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ q219
   have q221 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q214 q215 (@RankCircuits.Cash.Proof.aj ℝ q9 q218 q220)
   have q222 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (RankCircuits.Cash.Proof.preR q5 _ _ _ 64 q213) rfl
   let q223 := RankCircuits.Cash.Proof.pre q5 64 q216
   have q224 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.node q218 q220) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q223)
   have q225 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q221 q222 q224
   have q226 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q189 q212 q225
   have q227 := Grains.Proof.pre_pos _ 2 _ (Grains.Proof.lower _ _ _ q19 q20) Grains.Proof.eps_pos
   let q228 := RankCircuits.Cash.Proof.pre s.rate 1 RankCircuits.Cash.Proof.eps
   have q229 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q228 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q230 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q9 s.rate) q229
   let q231 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
   have q232 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q9 q231) (@Eq.refl Bool true)
   have q233 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q9 2) (@RankCircuits.Cash.Proof.normAtom ℝ q9 q2) q232
   let q234 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q231
   let q235 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q228
   have q236 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q233 q230 (@RankCircuits.Cash.Proof.aj ℝ q9 q234 q235)
   have q237 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 (RankCircuits.Cash.Proof.pre (wr k) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q238 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 (RankCircuits.Cash.Proof.pre (wr i) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q239 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q237 q238 q10
   have q240 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) q239
   let q241 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (wr k) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
     (wr i) 1 RankCircuits.Cash.Proof.eps))
   have q242 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.node q234 q235) q241
   have q243 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q236 q240 q242
   let q244 := RankCircuits.Cash.Proof.pre s.err 1 RankCircuits.Cash.Proof.eps
   have q245 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q9 q244) rfl
   have q246 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q9 q186) rfl
   have q247 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q9 q64) rfl
   have q248 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q186) (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q64)
   have q249 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q246 q247 q248
   let q250 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q244
   let q251 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q186) (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q64)
   have q252 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q245 q249 (@RankCircuits.Cash.Proof.aj ℝ q9 q250 q251)
   have q253 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q9 10) (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.normAtom ℝ q9 (we k)) (@RankCircuits.Cash.Proof.normAtom ℝ q9 (we i)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) q252
   have q254 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q243 q253 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q241 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q241))
   let q255 := RankCircuits.Cash.Proof.pre (wr a) 1 RankCircuits.Cash.Proof.eps
   have q256 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q255 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q257 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q9 (wr a)) q256
   have q258 := @RankCircuits.Cash.Proof.normAtom ℝ q9 (Db.diff w.q a b)
   let q259 := RankCircuits.Cash.Proof.pre (Db.diff w.q a b) 1 RankCircuits.Cash.Proof.eps
   have q260 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q9 q259) rfl
   have q261 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q9 2) q258 q260
   let q262 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q259
   let q263 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q255
   have q264 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q261 q257 (@RankCircuits.Cash.Proof.aj ℝ q9 q262 q263)
   let q265 := RankCircuits.Cash.Proof.pre (wr b) 1 RankCircuits.Cash.Proof.eps
   have q266 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q265 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q267 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q9 (wr b)) q266
   have q268 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q264 q267 (@RankCircuits.Cash.Proof.left0 ℝ _ q262 q263 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q262 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q263))
   have q269 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q9 (we a)) (@RankCircuits.Cash.Proof.normAtom ℝ q9 (we b)) (@RankCircuits.Cash.Proof.ajs ℝ q9 q13 q142)
   have q270 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q9 q141) rfl
   have q271 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q9 q12) rfl
   let q272 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q141
   let q273 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q12
   have q274 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q270 q271 (@RankCircuits.Cash.Proof.aj ℝ q9 q272 q273)
   have q275 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q9 10) q269 q274
   have q276 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q268 q275 (@RankCircuits.Cash.Proof.both ℝ _ _ q263 q272 q273 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q262 _ q272 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q272)
     (@RankCircuits.Cash.Proof.aj ℝ _ q262 _)) (@RankCircuits.Cash.Proof.aj ℝ _ q263 q273) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q277 := @RankCircuits.Cash.Proof.normAtom ℝ q9 (Db.minusK w.q b k)
   let q278 := RankCircuits.Cash.Proof.pre (Db.minusK w.q b k) 1 RankCircuits.Cash.Proof.eps
   have q279 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q9 q278) rfl
   have q280 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q9 2) q277 q279
   have q281 := @RankCircuits.Cash.Proof.normAtom ℝ q9 (w.wire b i)
   let q282 := RankCircuits.Cash.Proof.pre (w.wire b i) 1 RankCircuits.Cash.Proof.eps
   have q283 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q9 q282) rfl
   have q284 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q9 2) q281 q283
   let q285 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q278
   let q286 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q282
   have q287 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q280 q284 (@RankCircuits.Cash.Proof.aj ℝ q9 q285 q286)
   have q288 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q287 q267 (@RankCircuits.Cash.Proof.left1 ℝ _ q285 q286 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q286 _) (@RankCircuits.Cash.Proof.aj ℝ _ q285 _))
   have q289 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q9 (wr k)) q237
   have q290 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q288 q289 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q291 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q9 (wr i)) q238
   have q292 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q290 q291 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ q241 _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q241))
   let q293 := RankCircuits.Cash.Proof.pre (Db.proj alt.q b) 1 RankCircuits.Cash.Proof.eps
   have q294 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q293 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q295 := @RankCircuits.Cash.Proof.normAtom ℝ q9 (Db.proj alt.q b)
   have q296 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q9 q293) rfl
   have q297 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q9 2) q295 q296
   let q298 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q265
   let q299 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q293
   let q300 := RankCircuits.Cash.Proof.node q299 q298
   have q301 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q9 q298 q299) (@RankCircuits.Cash.Proof.aj ℝ q9 q286 q300)
   let q302 := RankCircuits.Cash.Proof.node q286 q300
   have q303 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q301 (@RankCircuits.Cash.Proof.aj ℝ q9 q285 q302)
   have q304 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.node q285 q302) q241
   have q305 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q303 q304
   have q306 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q292 (RankCircuits.Cash.Proof.normNeg _ _ _ q297 q294) q305
   have q307 := @RankCircuits.Cash.Proof.aLeaf ℝ q9 q265 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   let q308 := RankCircuits.Cash.Proof.node q299 q272
   have q309 := @RankCircuits.Cash.Proof.aj ℝ q9 q308 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q265)
   have q310 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q9 q272 q299) q307 q309
   let q311 := RankCircuits.Cash.Proof.node q308 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q265)
   have q312 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q310 (@RankCircuits.Cash.Proof.aj ℝ q9 q286 q311)
   let q313 := RankCircuits.Cash.Proof.node q286 q311
   have q314 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q312 (@RankCircuits.Cash.Proof.aj ℝ q9 q262 q313)
   let q315 := RankCircuits.Cash.Proof.node q262 q313
   have q316 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q314 (@RankCircuits.Cash.Proof.aj ℝ q9 q285 q315)
   let q317 := RankCircuits.Cash.Proof.node q241 q273
   have q318 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q9 q273 q241) (@RankCircuits.Cash.Proof.aj ℝ q9 q263 q317)
   have q319 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.node q285 q315) (RankCircuits.Cash.Proof.node q263 q317)
   have q320 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q316 q318 q319
   have q321 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q276 q306 q320
   have q322 := @RankCircuits.Cash.Proof.epsL ℝ q9 RankCircuits.Cash.Proof.eps
   have q323 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 1 1 q322) rfl
   have q324 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q5 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q5)) q323
   let q325 := q5 ^ 64
   let q326 := RankCircuits.Cash.Proof.pre q325⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q327 := RankCircuits.Cash.Proof.preL q6 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q9 q326)
   have q328 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q327 (@Eq.refl Bool true)
   have q329 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q9 q6) (@RankCircuits.Cash.Proof.normAtom ℝ q9 (q325⁻¹)) q328
   have q330 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q9 q6 q325) q329
   have q331 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q9 (q27⁻¹)) q330 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q332 := RankCircuits.Cash.Proof.pre q6 1 q326
   let q333 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q332
   let q334 := RankCircuits.Cash.Proof.pre q27⁻¹ 1 RankCircuits.Cash.Proof.eps
   let q335 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q334
   let q336 := RankCircuits.Cash.Proof.node q333 q142
   have q337 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q9 q142 q333) (@RankCircuits.Cash.Proof.aj ℝ q9 q335 q336)
   let q338 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q186) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q64)
   let q339 := RankCircuits.Cash.Proof.node q335 q336
   have q340 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q337 (@RankCircuits.Cash.Proof.aj ℝ q9 q338 q339)
   have q341 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.node q338 q339) q13
   have q342 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q340 q341
   let q343 := Scale.dust P.s + q6 / q325
   have q344 := RankCircuits.Cash.Proof.normAdd _ q343 _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ q3 _ _ _ _ q269 (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q9 (we k))
     (@RankCircuits.Cash.Proof.normAtom ℝ q9 (we i)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) (@RankCircuits.Cash.Proof.left0 ℝ _ q142 q13 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q142 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q13))) q331 q342
   have q345 := @RankCircuits.Cash.Proof.preL ℝ _ q5 RankCircuits.Cash.Proof.eps q332 q332 2 (@RankCircuits.Cash.Proof.epsL ℝ q9 q332)
   have q346 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q345 (@Eq.refl Bool true)
   have q347 := RankCircuits.Cash.Proof.preL q5 _ _ _ 2 (@RankCircuits.Cash.Proof.epsL ℝ q9 q141)
   have q348 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q347 rfl
   let q349 := RankCircuits.Cash.Proof.pre q5 2 q332
   let q350 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q349
   let q351 := RankCircuits.Cash.Proof.pre q5 2 q141
   let q352 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q351
   have q353 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q346 q348 (@RankCircuits.Cash.Proof.aj ℝ q9 q350 q352)
   have q354 := RankCircuits.Cash.Proof.preL q5 _ _ _ 2 (@RankCircuits.Cash.Proof.epsL ℝ q9 q334)
   have q355 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q354 rfl
   let q356 := RankCircuits.Cash.Proof.pre q5 2 q334
   let q357 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q356
   let q358 := RankCircuits.Cash.Proof.node q350 q352
   have q359 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q355 q353 (@RankCircuits.Cash.Proof.aj ℝ q9 q357 q358)
   have q360 := RankCircuits.Cash.Proof.preL q5 _ _ _ 2 (@RankCircuits.Cash.Proof.epsL ℝ q9 q186)
   have q361 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q360 rfl
   have q362 := RankCircuits.Cash.Proof.preL q5 _ _ _ 2 (@RankCircuits.Cash.Proof.epsL ℝ q9 q64)
   have q363 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q362 rfl
   let q364 := RankCircuits.Cash.Proof.pre q5 2 q186
   let q365 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q364
   let q366 := RankCircuits.Cash.Proof.pre q5 2 q64
   let q367 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q366
   have q368 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q361 q363 (@RankCircuits.Cash.Proof.aj ℝ q9 q365 q367)
   let q369 := RankCircuits.Cash.Proof.node q365 q367
   let q370 := RankCircuits.Cash.Proof.node q357 q358
   have q371 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q368 q359 (@RankCircuits.Cash.Proof.ajs ℝ q9 q369 q370)
   have q372 := RankCircuits.Cash.Proof.preL q5 _ _ _ 2 (@RankCircuits.Cash.Proof.epsL ℝ q9 q12)
   have q373 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q372 rfl
   let q374 := RankCircuits.Cash.Proof.pre q5 2 q12
   let q375 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q374
   have q376 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.node q370 q369) q375
   have q377 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q371 q373 q376
   have q378 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q324 q344 q377
   let q379 := RankCircuits.Cash.Proof.node q350 q285
   have q380 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q9 q285 q350) (@RankCircuits.Cash.Proof.aj ℝ q9 q379 q352)
   let q381 := RankCircuits.Cash.Proof.node q379 q352
   have q382 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q380 (@RankCircuits.Cash.Proof.aj ℝ q9 q357 q381)
   let q383 := RankCircuits.Cash.Proof.node q262 q369
   have q384 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q9 q262 q369) (@RankCircuits.Cash.Proof.aj ℝ q9 q383 q313)
   let q385 := RankCircuits.Cash.Proof.node q357 q381
   let q386 := RankCircuits.Cash.Proof.node q383 q313
   have q387 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q382 q384 (@RankCircuits.Cash.Proof.aj ℝ q9 q385 q386)
   let q388 := RankCircuits.Cash.Proof.node q263 q375
   have q389 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q9 q263 q375) (@RankCircuits.Cash.Proof.aj ℝ q9 q388 q317)
   have q390 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.node q385 q386) (RankCircuits.Cash.Proof.node q388 q317)
   have q391 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q387 q389 q390
   have q392 := RankCircuits.Cash.Proof.normAdd _ q8 _ _ _ q321 q378 q391
   have q393 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q356 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q394 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q351 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q395 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q349 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q396 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q278 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q397 := @RankCircuits.Cash.Proof.both ℝ _ q350 q285 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q349) (RankCircuits.Cash.Proof.leaf
     ⟨0, 2, 0⟩ q278) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q395 q396 q10
   have q398 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q397 q394 q10
   have q399 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q393 q398 q10
   have q400 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q282 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q401 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q265 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q402 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q293 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q403 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q141 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
   have q404 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q402 q403 q10
   have q405 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q404 q401 q10
   have q406 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q400 q405 q10
   have q407 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q259 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q408 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q364 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q409 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q366 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q410 := @RankCircuits.Cash.Proof.both ℝ _ q365 q367 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q364) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q366) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q408 q409 q10
   have q411 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q407 q410 q10
   have q412 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q411 q406 q10
   have q413 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q399 q412 q10
   have q414 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q255 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q415 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q374 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q416 := @RankCircuits.Cash.Proof.both ℝ _ q263 q375 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q255) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q374) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q414 q415 q10
   have q417 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 (RankCircuits.Cash.Proof.pre (wr k) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q418 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 (RankCircuits.Cash.Proof.pre (wr i) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q419 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q417 q418 q10
   have q420 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q12 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
   have q421 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q419 q420 q10
   have q422 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q416 q421 q10
   have q423 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q413 q422 q10
   let q424 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q349) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q278)
   let q425 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q351
   let q426 := RankCircuits.Cash.Proof.node q424 q250
   let q427 := RankCircuits.Cash.Proof.node q425 q251
   have q428 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q9 q250 q424) (@RankCircuits.Cash.Proof.ajs ℝ q9 q251 q425) (@RankCircuits.Cash.Proof.aj ℝ q9 q426 q427)
   let q429 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q356
   let q430 := RankCircuits.Cash.Proof.node q426 q427
   have q431 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q428 (@RankCircuits.Cash.Proof.aj ℝ q9 q429 q430)
   let q432 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q259
   let q433 := RankCircuits.Cash.Proof.node q432 q234
   let q434 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q364) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q366)
   have q435 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q9 q234 q432) (@RankCircuits.Cash.Proof.aj ℝ q9 q433 q434)
   have q436 := @RankCircuits.Cash.Proof.aj ℝ q9 q235 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q282)
   let q437 := RankCircuits.Cash.Proof.node q235 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q282)
   let q438 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q293) (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ q141)) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q265)
   have q439 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q436 (@RankCircuits.Cash.Proof.aj ℝ q9 q437 q438)
   let q440 := RankCircuits.Cash.Proof.node q433 q434
   let q441 := RankCircuits.Cash.Proof.node q437 q438
   have q442 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q435 q439 (@RankCircuits.Cash.Proof.aj ℝ q9 q440 q441)
   let q443 := RankCircuits.Cash.Proof.node q429 q430
   let q444 := RankCircuits.Cash.Proof.node q440 q441
   have q445 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q431 q442 (@RankCircuits.Cash.Proof.aj ℝ q9 q443 q444)
   let q446 := RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ q12
   have q447 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q419 (@RankCircuits.Cash.Proof.azl ℝ q9 q446)
   let q448 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q255) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q374)
   have q449 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q447 (@RankCircuits.Cash.Proof.aj ℝ q9 q448 q446)
   have q450 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.node q443 q444) (RankCircuits.Cash.Proof.node q448 q446)
   have q451 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q445 q449 q450
   have q452 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q254 (RankCircuits.Cash.Proof.normNeg _ _ _ q392 q423) q451
   have q454 := Grains.Proof.pre_pos _ 64 _ (Grains.Proof.lower _ _ _ q19 q20) Grains.Proof.eps_pos
   have q455 := @RankCircuits.Cash.Proof.preB ℝ _ q5 q332 RankCircuits.Cash.Proof.eps q332 2 64 (@RankCircuits.Cash.Proof.epsR ℝ q9 q332)
   have q456 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q455 (@Eq.refl Bool true)
   have q457 := RankCircuits.Cash.Proof.preR q5 _ _ _ 64 (@RankCircuits.Cash.Proof.epsR ℝ q9 q278)
   have q458 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q457 rfl
   let q459 := RankCircuits.Cash.Proof.pre q5 66 q332
   let q460 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q459
   let q461 := RankCircuits.Cash.Proof.pre q5 64 q278
   let q462 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q461
   have q463 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q456 q458 (@RankCircuits.Cash.Proof.ajs ℝ q9 q460 q462)
   have q464 := RankCircuits.Cash.Proof.preR q5 _ _ _ 64 (@RankCircuits.Cash.Proof.epsR ℝ q9 q244)
   have q465 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) q464 rfl
   let q466 := RankCircuits.Cash.Proof.node q462 q460
   let q467 := RankCircuits.Cash.Proof.pre q5 64 q244
   let q468 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q467
   have q469 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q463 q465 (@RankCircuits.Cash.Proof.aj ℝ q9 q466 q468)
   have q470 := RankCircuits.Cash.Proof.preB q5 _ _ _ 2 64 (@RankCircuits.Cash.Proof.epsR ℝ q9 q141)
   have q471 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q470 rfl
   have q472 := RankCircuits.Cash.Proof.preR q5 _ _ _ 64 (@RankCircuits.Cash.Proof.epsR ℝ q9 q186)
   have q473 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) q472 rfl
   have q474 := RankCircuits.Cash.Proof.preR q5 _ _ _ 64 (@RankCircuits.Cash.Proof.epsR ℝ q9 q64)
   have q475 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) q474 rfl
   let q476 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 64 q186)
   let q477 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 64 q64)
   have q478 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q473 q475 (@RankCircuits.Cash.Proof.ajs ℝ q9 q476 q477)
   let q479 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q5 66 q141)
   let q480 := RankCircuits.Cash.Proof.node q477 q476
   have q481 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q471 q478 (@RankCircuits.Cash.Proof.aj ℝ q9 q479 q480)
   have q482 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q469 q481 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q483 := RankCircuits.Cash.Proof.preB q5 _ _ _ 2 64 (@RankCircuits.Cash.Proof.epsR ℝ q9 q334)
   have q484 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q483 rfl
   let q485 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q5 66 q334)
   let q486 := RankCircuits.Cash.Proof.node q479 q480
   have q487 := @RankCircuits.Cash.Proof.aj ℝ q9 q485 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q466 q468) q486)
   have q488 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q484 q482 q487
   have q489 := RankCircuits.Cash.Proof.preR q5 _ _ _ 64 (@RankCircuits.Cash.Proof.epsR ℝ q9 q259)
   have q490 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q489 rfl
   have q491 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q231 RankCircuits.Cash.Proof.eps q231 64 (@RankCircuits.Cash.Proof.epsR ℝ q9 q231)
   have q492 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q491 (@Eq.refl Bool true)
   let q493 := RankCircuits.Cash.Proof.pre q5 64 q259
   let q494 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q493
   let q495 := RankCircuits.Cash.Proof.pre q5 64 q231
   let q496 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q495
   have q497 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q490 q492 (@RankCircuits.Cash.Proof.aj ℝ q9 q494 q496)
   have q498 := RankCircuits.Cash.Proof.preB q5 _ _ _ 2 64 (@RankCircuits.Cash.Proof.epsR ℝ q9 q186)
   have q499 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q498 rfl
   have q500 := RankCircuits.Cash.Proof.preB q5 _ _ _ 2 64 (@RankCircuits.Cash.Proof.epsR ℝ q9 q64)
   have q501 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q500 rfl
   let q502 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q5 66 q186)
   let q503 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q5 66 q64)
   have q504 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q499 q501 (@RankCircuits.Cash.Proof.ajs ℝ q9 q502 q503)
   let q505 := RankCircuits.Cash.Proof.node q494 q496
   let q506 := RankCircuits.Cash.Proof.node q503 q502
   have q507 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q497 q504 (@RankCircuits.Cash.Proof.aj ℝ q9 q505 q506)
   have q508 := RankCircuits.Cash.Proof.preR q5 _ _ _ 64 (@RankCircuits.Cash.Proof.epsR ℝ q9 q228)
   have q509 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q508 rfl
   have q510 := RankCircuits.Cash.Proof.preR q5 _ _ _ 64 (@RankCircuits.Cash.Proof.epsR ℝ q9 q282)
   have q511 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q510 rfl
   let q512 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q5 64 q228)
   let q513 := RankCircuits.Cash.Proof.pre q5 64 q282
   let q514 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q513
   have q515 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q509 q511 (@RankCircuits.Cash.Proof.aj ℝ q9 q512 q514)
   have q516 := RankCircuits.Cash.Proof.preR q5 _ _ _ 64 (@RankCircuits.Cash.Proof.epsR ℝ q9 q293)
   have q517 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q516 rfl
   have q518 := RankCircuits.Cash.Proof.preR q5 _ _ _ 64 (@RankCircuits.Cash.Proof.epsR ℝ q9 q141)
   have q519 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) q518 rfl
   let q520 := RankCircuits.Cash.Proof.pre q5 64 q293
   let q521 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q520
   let q522 := RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ (RankCircuits.Cash.Proof.pre q5 64 q141)
   have q523 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q517 q519 (@RankCircuits.Cash.Proof.aj ℝ q9 q521 q522)
   have q524 := RankCircuits.Cash.Proof.preR q5 _ _ _ 64 (@RankCircuits.Cash.Proof.epsR ℝ q9 q265)
   have q525 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q524 rfl
   let q526 := RankCircuits.Cash.Proof.node q521 q522
   let q527 := RankCircuits.Cash.Proof.pre q5 64 q265
   let q528 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q527
   have q529 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q523 q525 (@RankCircuits.Cash.Proof.aj ℝ q9 q526 q528)
   have q530 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q515 q529 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q531 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q507 q530 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q532 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q488 q531 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q533 := RankCircuits.Cash.Proof.preR q5 _ _ _ 64 (@RankCircuits.Cash.Proof.epsR ℝ q9 q255)
   have q534 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q533 rfl
   have q535 := RankCircuits.Cash.Proof.preB q5 _ _ _ 2 64 (@RankCircuits.Cash.Proof.epsR ℝ q9 q12)
   have q536 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q535 rfl
   let q537 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 64 q255)
   let q538 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q5 66 q12)
   have q539 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q534 q536 (@RankCircuits.Cash.Proof.aj ℝ q9 q537 q538)
   have q540 := RankCircuits.Cash.Proof.preR q5 _ _ _ 64 (@RankCircuits.Cash.Proof.epsR ℝ q9 q12)
   have q541 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) q540 rfl
   let q542 := RankCircuits.Cash.Proof.node q537 q538
   let q543 := RankCircuits.Cash.Proof.pre q5 64 q12
   let q544 := RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ q543
   have q545 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q539 q541 (@RankCircuits.Cash.Proof.aj ℝ q9 q542 q544)
   have q546 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q532 q545 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q548 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 4 4 q322) rfl
   have q549 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 2 2 q322) rfl
   have q550 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q324 q549
   have q551 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q550 q548
   have q552 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 8 8 q322) rfl
   have q553 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q551 q552
   have q554 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 16 16 q322) rfl
   have q555 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q553 q554
   have q556 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 32 32 q322) rfl
   have q557 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q555 q556
   have q558 := RankCircuits.Cash.Proof.preL q5 _ _ _ 64 (@RankCircuits.Cash.Proof.epsL ℝ q9 q326)
   have q559 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q558 rfl
   have q560 := @RankCircuits.Cash.Proof.ajs ℝ q9 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 64 q326)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q561 := Grains.Proof.invert _ _ _ _ _ q557 (@RankCircuits.Cash.Proof.normAtom ℝ q9 (q325⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q454 rfl) q559 q560
   have q562 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q326 RankCircuits.Cash.Proof.eps q326 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q326)
   have q563 := @RankCircuits.Cash.Proof.preB ℝ _ q5 q326 q130 q332 64 2 q562
   have q564 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q563 (@Eq.refl Bool true)
   let q565 := RankCircuits.Cash.Proof.pre q5 2 q130
   have q566 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q9 q565) (@Eq.refl Bool true)
   let q567 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q565
   have q568 := @RankCircuits.Cash.Proof.ajs ℝ q9 q567 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q459)
   have q569 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q566 q564 q568
   have q570 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q459 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q571 := @RankCircuits.Cash.Proof.left1 ℝ _ q462 q460 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q459) RankCircuits.Cash.Proof.z q462 q570 (@RankCircuits.Cash.Proof.azr ℝ q9 q462)
   have q572 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q571 (@RankCircuits.Cash.Proof.aj ℝ q9 q462 q468)
   let q573 := RankCircuits.Cash.Proof.node q462 q468
   have q574 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q572 (@RankCircuits.Cash.Proof.aj ℝ q9 q573 q486)
   let q575 := RankCircuits.Cash.Proof.node q573 q486
   have q576 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q574 (@RankCircuits.Cash.Proof.aj ℝ q9 q485 q575)
   let q577 := RankCircuits.Cash.Proof.node q485 q575
   let q578 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q505 q506) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q512 q514) (RankCircuits.Cash.Proof.node q526 q528))
   have q579 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q576 (@RankCircuits.Cash.Proof.aj ℝ q9 q577 q578)
   let q580 := RankCircuits.Cash.Proof.node q544 q567
   have q581 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q9 q544 q567) (@RankCircuits.Cash.Proof.aj ℝ q9 q542 q580)
   have q582 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.node q577 q578) (RankCircuits.Cash.Proof.node q542 q580)
   have q583 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q579 q581 q582
   have q585 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q5 q278 q29 _ 64 (@RankCircuits.Cash.Proof.preR ℝ _ q27 q278 _ q278 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q278))) rfl
   have q586 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q5 q244 q29 _ 64 (@RankCircuits.Cash.Proof.preR ℝ _ q27 q244 _ q244 1
     (@RankCircuits.Cash.Proof.epsR ℝ q9 q244))) rfl
   let q587 := RankCircuits.Cash.Proof.pre q27 1 q278
   let q588 := RankCircuits.Cash.Proof.pre q5 64 q587
   let q589 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q588
   let q590 := RankCircuits.Cash.Proof.pre q27 1 q244
   let q591 := RankCircuits.Cash.Proof.pre q5 64 q590
   let q592 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q591
   have q593 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q585 q586 (@RankCircuits.Cash.Proof.aj ℝ q9 q589 q592)
   have q594 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q5 _ _ _ 66 q172) rfl
   have q595 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (RankCircuits.Cash.Proof.preL q5 _ _ _ 64 q105) rfl
   have q596 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (RankCircuits.Cash.Proof.preL q5 _ _ _ 64 q213) rfl
   let q597 := RankCircuits.Cash.Proof.pre q5 64 q109
   let q598 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q597
   let q599 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q223
   have q600 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q595 q596 (@RankCircuits.Cash.Proof.ajs ℝ q9 q598 q599)
   let q601 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q5 66 q175)
   let q602 := RankCircuits.Cash.Proof.node q599 q598
   have q603 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q594 q600 (@RankCircuits.Cash.Proof.aj ℝ q9 q601 q602)
   have q604 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q593 q603 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q605 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q5 q334 q29 _ 66 (@RankCircuits.Cash.Proof.preR ℝ _ q27 q334 _ q334 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q334))) rfl
   let q606 := RankCircuits.Cash.Proof.pre q27 1 q334
   let q607 := RankCircuits.Cash.Proof.pre q5 66 q606
   let q608 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q589 q592) (RankCircuits.Cash.Proof.node q601 q602)
   have q609 := @RankCircuits.Cash.Proof.ajs ℝ q9 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q607) q608
   have q610 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q605 q604 q609
   have q611 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q5 q259 q29 _ 64 (@RankCircuits.Cash.Proof.preR ℝ _ q27 q259 _ q259 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q259))) rfl
   have q612 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q5 q231 q29 _ 64 (@RankCircuits.Cash.Proof.preR ℝ _ q27 q231 _ q231 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q231))) rfl
   let q613 := RankCircuits.Cash.Proof.pre q27 1 q259
   let q614 := RankCircuits.Cash.Proof.pre q5 64 q613
   let q615 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q614
   let q616 := RankCircuits.Cash.Proof.pre q27 1 q231
   let q617 := RankCircuits.Cash.Proof.pre q5 64 q616
   let q618 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q617
   have q619 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q611 q612 (@RankCircuits.Cash.Proof.ajs ℝ q9 q615 q618)
   have q620 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q5 _ _ _ 66 q105) rfl
   have q621 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q5 _ _ _ 66 q213) rfl
   let q622 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q5 66 q109)
   let q623 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q5 66 q216)
   have q624 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q620 q621 (@RankCircuits.Cash.Proof.ajs ℝ q9 q622 q623)
   let q625 := RankCircuits.Cash.Proof.node q618 q615
   let q626 := RankCircuits.Cash.Proof.node q623 q622
   have q627 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q619 q624 (@RankCircuits.Cash.Proof.ajs ℝ q9 q625 q626)
   have q628 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q5 q228 q29 _ 64 (@RankCircuits.Cash.Proof.preR ℝ _ q27 q228 _ q228 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q228))) rfl
   have q629 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q5 q282 q29 _ 64 (@RankCircuits.Cash.Proof.preR ℝ _ q27 q282 _ q282 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q282))) rfl
   let q630 := RankCircuits.Cash.Proof.pre q27 1 q228
   let q631 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q5 64 q630)
   let q632 := RankCircuits.Cash.Proof.pre q27 1 q282
   let q633 := RankCircuits.Cash.Proof.pre q5 64 q632
   let q634 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q633
   have q635 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q628 q629 (@RankCircuits.Cash.Proof.aj ℝ q9 q631 q634)
   have q636 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q5 q293 q29 _ 64 (@RankCircuits.Cash.Proof.preR ℝ _ q27 q293 _ q293 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q293))) rfl
   have q637 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) (RankCircuits.Cash.Proof.preL q5 _ _ _ 64 q172) rfl
   let q638 := RankCircuits.Cash.Proof.pre q27 1 q293
   let q639 := RankCircuits.Cash.Proof.pre q5 64 q638
   let q640 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q639
   let q641 := RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ q182
   have q642 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q636 q637 (@RankCircuits.Cash.Proof.aj ℝ q9 q640 q641)
   have q643 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q5 q265 q29 _ 64 (@RankCircuits.Cash.Proof.preR ℝ _ q27 q265 _ q265 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q265))) rfl
   let q644 := RankCircuits.Cash.Proof.node q640 q641
   let q645 := RankCircuits.Cash.Proof.pre q27 1 q265
   let q646 := RankCircuits.Cash.Proof.pre q5 64 q645
   let q647 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q646
   have q648 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q642 q643 (@RankCircuits.Cash.Proof.aj ℝ q9 q644 q647)
   have q649 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q635 q648 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q650 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q627 q649 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q651 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q610 q650 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q652 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q5 q255 q29 _ 64 (@RankCircuits.Cash.Proof.preR ℝ _ q27 q255 _ q255 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q255))) rfl
   have q653 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q5 _ _ _ 66 q55) rfl
   let q654 := RankCircuits.Cash.Proof.pre q27 1 q255
   let q655 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 64 q654)
   let q656 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q5 66 q58)
   have q657 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q652 q653 (@RankCircuits.Cash.Proof.ajs ℝ q9 q655 q656)
   have q658 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) (RankCircuits.Cash.Proof.preL q5 _ _ _ 64 q55) rfl
   have q659 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q5 _ _ _ 2 q131) rfl
   let q660 := RankCircuits.Cash.Proof.pre q5 64 q58
   let q661 := RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ q660
   let q662 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q5 2 q134)
   have q663 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q658 q659 (@RankCircuits.Cash.Proof.aj ℝ q9 q661 q662)
   let q664 := RankCircuits.Cash.Proof.node q661 q662
   have q665 := @RankCircuits.Cash.Proof.ajs ℝ q9 (RankCircuits.Cash.Proof.node q656 q655) q664
   have q666 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q657 q663 q665
   have q667 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q651 q666 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q669 := @RankCircuits.Cash.Proof.epsL ℝ q9 (RankCircuits.Cash.Proof.pre q5 66 RankCircuits.Cash.Proof.eps)
   have q670 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q669 rfl
   have q671 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q606 RankCircuits.Cash.Proof.eps q606 66 (@RankCircuits.Cash.Proof.epsR ℝ q9 q606)
   have q672 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q671 (@Eq.refl Bool true)
   let q673 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q5 66 RankCircuits.Cash.Proof.eps)
   have q674 := @RankCircuits.Cash.Proof.aj ℝ q9 q673 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q607)
   have q675 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q670 q672 q674
   have q676 := RankCircuits.Cash.Proof.preL q27 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q9 q334)
   have q677 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q676 rfl
   have q678 := @RankCircuits.Cash.Proof.ajs ℝ q9 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q606) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q679 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q9 q27) (@RankCircuits.Cash.Proof.normAtom ℝ q9 (q27⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q49 rfl) q677 q678
   let q680 := RankCircuits.Cash.Proof.node q673 q655
   have q681 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q9 q655 q673) (@RankCircuits.Cash.Proof.aj ℝ q9 q656 q680)
   let q682 := RankCircuits.Cash.Proof.node q656 q680
   have q683 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q681 (@RankCircuits.Cash.Proof.aj ℝ q9 q664 q682)
   have q684 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q607 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q685 := @RankCircuits.Cash.Proof.left1 ℝ _ q608 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q607) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q607) RankCircuits.Cash.Proof.z q608 q684 (@RankCircuits.Cash.Proof.azr ℝ q9 q608)
   let q686 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q631 q634) (RankCircuits.Cash.Proof.node q644 q647)) (RankCircuits.Cash.Proof.node q626 q625)
   have q687 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q685 (@RankCircuits.Cash.Proof.aj ℝ q9 q608 q686)
   have q688 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.node q664 q682) (RankCircuits.Cash.Proof.node q608 q686)
   have q689 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q683 q687 q688
   have q691 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 2 64 q322) rfl
   have q692 := @RankCircuits.Cash.Proof.preB ℝ _ q5 RankCircuits.Cash.Proof.eps q654 q654 2 62 (@RankCircuits.Cash.Proof.epsL ℝ q9 q654)
   have q693 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q692 (@Eq.refl Bool true)
   have q694 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q691 q693 (@RankCircuits.Cash.Proof.aj ℝ q9 q673 q655)
   have q695 := @RankCircuits.Cash.Proof.preB ℝ _ q5 RankCircuits.Cash.Proof.eps q58 q58 2 64 (@RankCircuits.Cash.Proof.epsL ℝ q9 q58)
   have q696 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q695 (@Eq.refl Bool true)
   have q697 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q694 q696 (@RankCircuits.Cash.Proof.ajs ℝ q9 q680 q656)
   have q698 := RankCircuits.Cash.Proof.preB q5 _ _ _ 2 62 (@RankCircuits.Cash.Proof.epsL ℝ q9 q58)
   have q699 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) (⟨0, 10, 0⟩) q698 rfl
   have q700 := @RankCircuits.Cash.Proof.preL ℝ _ q5 RankCircuits.Cash.Proof.eps q134 q134 2 (@RankCircuits.Cash.Proof.epsL ℝ q9 q134)
   have q701 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q700 (@Eq.refl Bool true)
   have q702 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q699 q701 (@RankCircuits.Cash.Proof.aj ℝ q9 q661 q662)
   have q703 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q697 q702 (@RankCircuits.Cash.Proof.ajs ℝ q9 q682 q664)
   have q704 := @RankCircuits.Cash.Proof.preB ℝ _ q5 RankCircuits.Cash.Proof.eps q616 q616 2 62 (@RankCircuits.Cash.Proof.epsL ℝ q9 q616)
   have q705 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q704 (@Eq.refl Bool true)
   have q706 := @RankCircuits.Cash.Proof.preB ℝ _ q5 RankCircuits.Cash.Proof.eps q613 q613 2 62 (@RankCircuits.Cash.Proof.epsL ℝ q9 q613)
   have q707 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q706 (@Eq.refl Bool true)
   have q708 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q705 q707 (@RankCircuits.Cash.Proof.aj ℝ q9 q618 q615)
   have q709 := @RankCircuits.Cash.Proof.preB ℝ _ q5 RankCircuits.Cash.Proof.eps q216 q216 2 64 (@RankCircuits.Cash.Proof.epsL ℝ q9 q216)
   have q710 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q709 (@Eq.refl Bool true)
   have q711 := @RankCircuits.Cash.Proof.preB ℝ _ q5 RankCircuits.Cash.Proof.eps q109 q109 2 64 (@RankCircuits.Cash.Proof.epsL ℝ q9 q109)
   have q712 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q711 (@Eq.refl Bool true)
   have q713 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q710 q712 (@RankCircuits.Cash.Proof.aj ℝ q9 q623 q622)
   have q714 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q708 q713 (@RankCircuits.Cash.Proof.ajs ℝ q9 q625 q626)
   have q715 := @RankCircuits.Cash.Proof.preB ℝ _ q5 RankCircuits.Cash.Proof.eps q632 q632 2 62 (@RankCircuits.Cash.Proof.epsL ℝ q9 q632)
   have q716 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q715 (@Eq.refl Bool true)
   have q717 := @RankCircuits.Cash.Proof.preB ℝ _ q5 RankCircuits.Cash.Proof.eps q630 q630 2 62 (@RankCircuits.Cash.Proof.epsL ℝ q9 q630)
   have q718 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q717 (@Eq.refl Bool true)
   have q719 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q716 q718 (@RankCircuits.Cash.Proof.ajs ℝ q9 q634 q631)
   have q720 := @RankCircuits.Cash.Proof.preB ℝ _ q5 RankCircuits.Cash.Proof.eps q175 q175 2 62 (@RankCircuits.Cash.Proof.epsL ℝ q9 q175)
   have q721 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) (⟨0, 10, 0⟩) q720 (@Eq.refl Bool true)
   have q722 := @RankCircuits.Cash.Proof.preB ℝ _ q5 RankCircuits.Cash.Proof.eps q638 q638 2 62 (@RankCircuits.Cash.Proof.epsL ℝ q9 q638)
   have q723 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q722 (@Eq.refl Bool true)
   have q724 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q721 q723 (@RankCircuits.Cash.Proof.ajs ℝ q9 q641 q640)
   have q725 := @RankCircuits.Cash.Proof.preB ℝ _ q5 RankCircuits.Cash.Proof.eps q645 q645 2 62 (@RankCircuits.Cash.Proof.epsL ℝ q9 q645)
   have q726 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q725 (@Eq.refl Bool true)
   have q727 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q726 q724 (@RankCircuits.Cash.Proof.ajs ℝ q9 q647 q644)
   have q728 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q719 q727 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q729 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q714 q728 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q730 := @RankCircuits.Cash.Proof.preB ℝ _ q5 RankCircuits.Cash.Proof.eps q590 q590 2 62 (@RankCircuits.Cash.Proof.epsL ℝ q9 q590)
   have q731 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) q730 (@Eq.refl Bool true)
   have q732 := @RankCircuits.Cash.Proof.preB ℝ _ q5 RankCircuits.Cash.Proof.eps q587 q587 2 62 (@RankCircuits.Cash.Proof.epsL ℝ q9 q587)
   have q733 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q732 (@Eq.refl Bool true)
   have q734 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q731 q733 (@RankCircuits.Cash.Proof.ajs ℝ q9 q592 q589)
   have q735 := RankCircuits.Cash.Proof.preB q5 _ _ _ 2 64 (@RankCircuits.Cash.Proof.epsL ℝ q9 q175)
   have q736 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q735 rfl
   have q737 := RankCircuits.Cash.Proof.preB q5 _ _ _ 2 62 (@RankCircuits.Cash.Proof.epsL ℝ q9 q109)
   have q738 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) q737 rfl
   have q739 := RankCircuits.Cash.Proof.preB q5 _ _ _ 2 62 (@RankCircuits.Cash.Proof.epsL ℝ q9 q216)
   have q740 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) q739 rfl
   have q741 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q738 q740 (@RankCircuits.Cash.Proof.ajs ℝ q9 q598 q599)
   have q742 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q736 q741 (@RankCircuits.Cash.Proof.aj ℝ q9 q601 q602)
   have q743 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q734 q742 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q744 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q729 q743 (@RankCircuits.Cash.Proof.ajs ℝ q9 q686 q608)
   have q745 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q703 q744 q688
   have q747 := RankCircuits.Cash.Proof.preR q27 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q228)
   have q748 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q5 _ _ _ 62 q747) rfl
   have q749 := RankCircuits.Cash.Proof.preR q27 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q255)
   have q750 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q5 _ _ _ 62 q749) rfl
   let q751 := RankCircuits.Cash.Proof.pre q5 62 q630
   let q752 := RankCircuits.Cash.Proof.pre q5 62 q654
   have q753 := @RankCircuits.Cash.Proof.ajs ℝ q9 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q751) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q752)
   have q754 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q748 q750 q753
   have q755 := RankCircuits.Cash.Proof.heqMul _ _ _ (@RankCircuits.Cash.Proof.certify ℝ _ _ _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ q235 _ (@RankCircuits.Cash.Proof.normAtom ℝ q9 (wr a)) q230
     (@RankCircuits.Cash.Proof.ajs ℝ _ _ q235)) (@rate P K I w a b k i w' alt s e)) q754
   have q756 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q752 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q757 := RankCircuits.Cash.Proof.pre q5 64 RankCircuits.Cash.Proof.eps
   let q758 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q757
   have q759 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q756 (@RankCircuits.Cash.Proof.azr ℝ q9 q758)
   let q760 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q660
   have q761 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q759 (@RankCircuits.Cash.Proof.aj ℝ q9 q758 q760)
   have q762 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.node q758 q760) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ (RankCircuits.Cash.Proof.pre q5 62 q58)) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q134))
   have q763 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q761 q762
   have q764 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q751 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q765 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre q5 62 q632)
   have q766 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q764 (@RankCircuits.Cash.Proof.azr ℝ q9 q765)
   let q767 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 62 q645)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ (RankCircuits.Cash.Proof.pre q5 62 q175))
     (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 62 q638)))
   have q768 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q766 (@RankCircuits.Cash.Proof.aj ℝ q9 q765 q767)
   let q769 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 62 q616)) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre q5 62 q613)))
     (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q223) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q597))
   let q770 := RankCircuits.Cash.Proof.node q765 q767
   have q771 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q768 (@RankCircuits.Cash.Proof.aj ℝ q9 q769 q770)
   have q772 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.node q769 q770) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 62 q590))
     (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre q5 62 q587))) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q182) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩
     (RankCircuits.Cash.Proof.pre q5 62 q109)) (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 62 q216)))))
   have q773 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q771 q772
   have q774 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q763 q773 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q776 := RankCircuits.Cash.Proof.preB q5 _ _ _ 64 63 (@RankCircuits.Cash.Proof.epsL ℝ q9 q29)
   have q777 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q776 rfl
   have q778 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q5 q58 q29 _ 64 63 (@RankCircuits.Cash.Proof.preB ℝ _ q27 q12 _ q12 1 1
     (@RankCircuits.Cash.Proof.epsR ℝ q9 q12))) rfl
   let q779 := RankCircuits.Cash.Proof.pre q5 127 q29
   let q780 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q779
   let q781 := RankCircuits.Cash.Proof.pre q27 2 q12
   let q782 := RankCircuits.Cash.Proof.pre q5 127 q781
   let q783 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q782
   have q784 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q777 q778 (@RankCircuits.Cash.Proof.ajs ℝ q9 q780 q783)
   have q785 := RankCircuits.Cash.Proof.preB q27 _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q12)
   have q786 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 62 63 q785) rfl
   have q787 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q5 q134 q29 _ 63 (@RankCircuits.Cash.Proof.preB ℝ _ q27 q130 _ q130 1 1
     (@RankCircuits.Cash.Proof.epsR ℝ q9 q130))) rfl
   let q788 := RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ (RankCircuits.Cash.Proof.pre q5 125 q781)
   let q789 := RankCircuits.Cash.Proof.pre q27 2 q130
   let q790 := RankCircuits.Cash.Proof.pre q5 63 q789
   let q791 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q790
   have q792 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q786 q787 (@RankCircuits.Cash.Proof.ajs ℝ q9 q788 q791)
   have q793 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q784 q792 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q794 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q5 q616 q29 _ 62 63 (@RankCircuits.Cash.Proof.preB ℝ _ q27 q231 _ q231 1 1
     (@RankCircuits.Cash.Proof.epsR ℝ q9 q231))) rfl
   have q795 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q5 q613 q29 _ 62 63 (@RankCircuits.Cash.Proof.preB ℝ _ q27 q259 _ q259 1 1
     (@RankCircuits.Cash.Proof.epsR ℝ q9 q259))) rfl
   let q796 := RankCircuits.Cash.Proof.pre q5 125 (RankCircuits.Cash.Proof.pre q27 2 q231)
   let q797 := RankCircuits.Cash.Proof.pre q5 125 (RankCircuits.Cash.Proof.pre q27 2 q259)
   have q798 := @RankCircuits.Cash.Proof.ajs ℝ q9 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q796) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q797)
   have q799 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q794 q795 q798
   have q800 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q5 q216 q29 _ 64 63 (@RankCircuits.Cash.Proof.preB ℝ _ q27 q186 _ q186 1 1
     (@RankCircuits.Cash.Proof.epsR ℝ q9 q186))) rfl
   have q801 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q5 q109 q29 _ 64 63 (@RankCircuits.Cash.Proof.preB ℝ _ q27 q64 _ q64 1 1
     (@RankCircuits.Cash.Proof.epsR ℝ q9 q64))) rfl
   let q802 := RankCircuits.Cash.Proof.pre q27 2 q186
   let q803 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q5 127 q802)
   let q804 := RankCircuits.Cash.Proof.pre q27 2 q64
   let q805 := RankCircuits.Cash.Proof.pre q5 127 q804
   let q806 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q805
   have q807 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q800 q801 (@RankCircuits.Cash.Proof.aj ℝ q9 q803 q806)
   have q808 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q799 q807 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q809 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q5 q175 q29 _ 62 63 (@RankCircuits.Cash.Proof.preB ℝ _ q27 q141 _ q141 1 1
     (@RankCircuits.Cash.Proof.epsR ℝ q9 q141))) rfl
   have q810 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q5 q638 q29 _ 62 63 (@RankCircuits.Cash.Proof.preB ℝ _ q27 q293 _ q293 1 1
     (@RankCircuits.Cash.Proof.epsR ℝ q9 q293))) rfl
   let q811 := RankCircuits.Cash.Proof.pre q27 2 q141
   let q812 := RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ (RankCircuits.Cash.Proof.pre q5 125 q811)
   let q813 := RankCircuits.Cash.Proof.pre q5 125 (RankCircuits.Cash.Proof.pre q27 2 q293)
   let q814 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q813
   have q815 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q809 q810 (@RankCircuits.Cash.Proof.aj ℝ q9 q812 q814)
   have q816 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q5 q645 q29 _ 62 63 (@RankCircuits.Cash.Proof.preB ℝ _ q27 q265 _ q265 1 1
     (@RankCircuits.Cash.Proof.epsR ℝ q9 q265))) rfl
   let q817 := RankCircuits.Cash.Proof.pre q5 125 (RankCircuits.Cash.Proof.pre q27 2 q265)
   let q818 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q817
   let q819 := RankCircuits.Cash.Proof.node q812 q814
   have q820 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q816 q815 (@RankCircuits.Cash.Proof.aj ℝ q9 q818 q819)
   have q821 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q5 q632 q29 _ 62 63 (@RankCircuits.Cash.Proof.preB ℝ _ q27 q282 _ q282 1 1
     (@RankCircuits.Cash.Proof.epsR ℝ q9 q282))) rfl
   let q822 := RankCircuits.Cash.Proof.pre q5 125 (RankCircuits.Cash.Proof.pre q27 2 q282)
   have q823 := @RankCircuits.Cash.Proof.ajs ℝ q9 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q822) (RankCircuits.Cash.Proof.node q818 q819)
   have q824 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q821 q820 q823
   have q825 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q808 q824 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q826 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q5 q590 q29 _ 62 63 (@RankCircuits.Cash.Proof.preB ℝ _ q27 q244 _ q244 1 1
     (@RankCircuits.Cash.Proof.epsR ℝ q9 q244))) rfl
   have q827 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q5 q587 q29 _ 62 63 (@RankCircuits.Cash.Proof.preB ℝ _ q27 q278 _ q278 1 1
     (@RankCircuits.Cash.Proof.epsR ℝ q9 q278))) rfl
   let q828 := RankCircuits.Cash.Proof.pre q27 2 q244
   let q829 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 125 q828)
   let q830 := RankCircuits.Cash.Proof.pre q5 125 (RankCircuits.Cash.Proof.pre q27 2 q278)
   have q831 := @RankCircuits.Cash.Proof.ajs ℝ q9 q829 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q830)
   have q832 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q826 q827 q831
   have q833 := RankCircuits.Cash.Proof.preB q27 _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q64)
   have q834 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 62 63 q833) rfl
   have q835 := RankCircuits.Cash.Proof.preB q27 _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q186)
   have q836 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 62 63 q835) rfl
   let q837 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 125 q804)
   let q838 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 125 q802)
   have q839 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q834 q836 (@RankCircuits.Cash.Proof.aj ℝ q9 q837 q838)
   have q840 := RankCircuits.Cash.Proof.preB q27 _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q141)
   have q841 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 64 63 q840) rfl
   let q842 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q5 127 q811)
   let q843 := RankCircuits.Cash.Proof.node q837 q838
   have q844 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q841 q839 (@RankCircuits.Cash.Proof.ajs ℝ q9 q842 q843)
   have q845 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q832 q844 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q846 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q825 q845 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q847 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q793 q846 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q849 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ q258 (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ q298 _ q277 q267 (@RankCircuits.Cash.Proof.aj ℝ _ _ q298))
     (@RankCircuits.Cash.Proof.right1 ℝ _ _ q298 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q298) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))) q281 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ q298 _ _ _
     (@RankCircuits.Cash.Proof.ajs ℝ _ q298 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q850 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q293
   let q851 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q282
   let q852 := RankCircuits.Cash.Proof.node q850 q298
   have q853 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q9 q298 q850) (@RankCircuits.Cash.Proof.aj ℝ q9 q851 q852)
   let q854 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q259
   let q855 := RankCircuits.Cash.Proof.node q851 q852
   have q856 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q853 (@RankCircuits.Cash.Proof.aj ℝ q9 q854 q855)
   let q857 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q278
   have q858 := @RankCircuits.Cash.Proof.aj ℝ q9 q857 (RankCircuits.Cash.Proof.node q854 q855)
   have q859 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q856 q858
   have q860 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q293 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q861 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q849 (RankCircuits.Cash.Proof.normNeg _ _ _ q295 q860) q859
   have q862 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ q3 _ _ _ _ q269 (@RankCircuits.Cash.Proof.normAtom ℝ q9 (we k)) (@RankCircuits.Cash.Proof.left0 ℝ _ q142 q13 _ _ _
     (@RankCircuits.Cash.Proof.ajs ℝ _ q142 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q13))) (@RankCircuits.Cash.Proof.normAtom ℝ q9 (we i)) (@RankCircuits.Cash.Proof.left0 ℝ _ _ q13 _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ q142 _ q338 _
     (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ q338 q142)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q13))
   have q863 := RankCircuits.Cash.Proof.normAdd _ q343 _ _ _ q862 q331 q342
   have q864 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q9 q334)
   have q865 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q864 rfl
   have q866 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q9 q332)
   have q867 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q866 rfl
   have q868 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q9 q141)
   have q869 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q868 rfl
   let q870 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 1 q332)
   let q871 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 1 q141)
   have q872 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q867 q869 (@RankCircuits.Cash.Proof.ajs ℝ q9 q870 q871)
   let q873 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 1 q334)
   let q874 := RankCircuits.Cash.Proof.node q871 q870
   have q875 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q865 q872 (@RankCircuits.Cash.Proof.aj ℝ q9 q873 q874)
   have q876 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q9 q186)
   have q877 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q876 rfl
   have q878 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q9 q64)
   have q879 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q878 rfl
   let q880 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 1 q186)
   let q881 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 1 q64)
   have q882 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q877 q879 (@RankCircuits.Cash.Proof.ajs ℝ q9 q880 q881)
   let q883 := RankCircuits.Cash.Proof.node q881 q880
   let q884 := RankCircuits.Cash.Proof.node q873 q874
   have q885 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q882 q875 (@RankCircuits.Cash.Proof.ajs ℝ q9 q883 q884)
   have q886 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q9 q12)
   have q887 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q886 rfl
   let q888 := RankCircuits.Cash.Proof.node q884 q883
   let q889 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 1 q12)
   have q890 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q885 q887 (@RankCircuits.Cash.Proof.ajs ℝ q9 q888 q889)
   have q891 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q9 q5) q863 q890
   let q892 := RankCircuits.Cash.Proof.node q889 q298
   have q893 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q9 q298 q889) (@RankCircuits.Cash.Proof.aj ℝ q9 q850 q892)
   let q894 := RankCircuits.Cash.Proof.node q850 q892
   have q895 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q893 (@RankCircuits.Cash.Proof.aj ℝ q9 q851 q894)
   let q896 := RankCircuits.Cash.Proof.node q851 q894
   have q897 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q895 (@RankCircuits.Cash.Proof.aj ℝ q9 q854 q896)
   let q898 := RankCircuits.Cash.Proof.node q854 q896
   have q899 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q897 (@RankCircuits.Cash.Proof.aj ℝ q9 q857 q898)
   have q900 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.node q857 q898) q888
   have q901 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q899 q900
   have q902 := RankCircuits.Cash.Proof.normAdd _ (q5 * (q3 + we k + we i + q7)) _ _ _ q861 q891 q901
   let q903 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q231
   let q904 := RankCircuits.Cash.Proof.node q854 q903
   have q905 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q9 q854 q903) (@RankCircuits.Cash.Proof.aj ℝ q9 q904 q896)
   let q906 := RankCircuits.Cash.Proof.node q904 q896
   have q907 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q905 (@RankCircuits.Cash.Proof.aj ℝ q9 q857 q906)
   have q908 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.node q857 q906) q888
   have q909 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q907 q908
   have q910 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q231 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q911 := @RankCircuits.Cash.Proof.normNeg ℝ _ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q231) q903 (@RankCircuits.Cash.Proof.normAtom ℝ q9 q2) q910
   have q912 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q902 q911 q909
   have q913 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q912 (diff e)
   have q914 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q457 rfl
   have q915 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q510 rfl
   have q916 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q516 rfl
   have q917 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q524 rfl
   have q918 := RankCircuits.Cash.Proof.preB q5 _ _ _ 1 64 (@RankCircuits.Cash.Proof.epsR ℝ q9 q12)
   have q919 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q918 rfl
   let q920 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 65 q12)
   let q921 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q527
   have q922 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q919 q917 (@RankCircuits.Cash.Proof.aj ℝ q9 q920 q921)
   let q923 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q520
   let q924 := RankCircuits.Cash.Proof.node q920 q921
   have q925 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q916 q922 (@RankCircuits.Cash.Proof.aj ℝ q9 q923 q924)
   let q926 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q513
   let q927 := RankCircuits.Cash.Proof.node q923 q924
   have q928 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q915 q925 (@RankCircuits.Cash.Proof.aj ℝ q9 q926 q927)
   have q929 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q489 rfl
   have q930 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q491 rfl
   let q931 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q493
   let q932 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q495
   have q933 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q929 q930 (@RankCircuits.Cash.Proof.aj ℝ q9 q931 q932)
   let q934 := RankCircuits.Cash.Proof.node q931 q932
   let q935 := RankCircuits.Cash.Proof.node q926 q927
   have q936 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q933 q928 (@RankCircuits.Cash.Proof.aj ℝ q9 q934 q935)
   let q937 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q461
   let q938 := RankCircuits.Cash.Proof.node q934 q935
   have q939 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q914 q936 (@RankCircuits.Cash.Proof.aj ℝ q9 q937 q938)
   have q940 := RankCircuits.Cash.Proof.preB q5 _ _ _ 1 64 (@RankCircuits.Cash.Proof.epsR ℝ q9 q334)
   have q941 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q940 rfl
   have q942 := RankCircuits.Cash.Proof.preB q5 _ _ _ 1 64 (@RankCircuits.Cash.Proof.epsR ℝ q9 q141)
   have q943 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q942 rfl
   have q944 := RankCircuits.Cash.Proof.preB q5 _ _ _ 1 64 (@RankCircuits.Cash.Proof.epsR ℝ q9 q332)
   have q945 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q944 rfl
   let q946 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 65 q141)
   let q947 := RankCircuits.Cash.Proof.pre q5 65 q332
   let q948 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q947
   have q949 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q943 q945 (@RankCircuits.Cash.Proof.aj ℝ q9 q946 q948)
   let q950 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 65 q334)
   let q951 := RankCircuits.Cash.Proof.node q946 q948
   have q952 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q941 q949 (@RankCircuits.Cash.Proof.aj ℝ q9 q950 q951)
   have q953 := RankCircuits.Cash.Proof.preB q5 _ _ _ 1 64 (@RankCircuits.Cash.Proof.epsR ℝ q9 q64)
   have q954 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q953 rfl
   have q955 := RankCircuits.Cash.Proof.preB q5 _ _ _ 1 64 (@RankCircuits.Cash.Proof.epsR ℝ q9 q186)
   have q956 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q955 rfl
   let q957 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 65 q64)
   let q958 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 65 q186)
   have q959 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q954 q956 (@RankCircuits.Cash.Proof.ajs ℝ q9 q957 q958)
   let q960 := RankCircuits.Cash.Proof.node q958 q957
   have q961 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.node q950 q951) q960
   have q962 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q952 q959 q961
   have q963 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q939 q962 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q964 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q913 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q454 rfl) q963
   let q965 := RankCircuits.Cash.Proof.pre q5 1 q130
   have q966 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q9 q965) (@Eq.refl Bool true)
   have q967 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 64 1 q562) rfl
   let q968 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q965
   have q969 := @RankCircuits.Cash.Proof.aj ℝ q9 q968 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q947)
   have q970 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q966 q967 q969
   have q971 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q947 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q972 := @RankCircuits.Cash.Proof.left1 ℝ _ q946 q948 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q947) RankCircuits.Cash.Proof.z q946 q971 (@RankCircuits.Cash.Proof.azr ℝ q9 q946)
   have q973 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q972 (@RankCircuits.Cash.Proof.aj ℝ q9 q950 q946)
   let q974 := RankCircuits.Cash.Proof.node q950 q946
   have q975 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q973 (@RankCircuits.Cash.Proof.aj ℝ q9 q974 q960)
   let q976 := RankCircuits.Cash.Proof.node q968 q937
   have q977 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q9 q937 q968) (@RankCircuits.Cash.Proof.aj ℝ q9 q976 q938)
   have q978 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.node q976 q938) (RankCircuits.Cash.Proof.node q974 q960)
   have q979 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q977 q975 q978
   have q980 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q964 (RankCircuits.Cash.Proof.heqMul _ _ _ q561 q970) q979
   have q981 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q5 _ _ _ 1 q131) rfl
   have q982 := RankCircuits.Cash.Proof.preR q27 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q278)
   have q983 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q5 _ _ _ 64 q982) rfl
   let q984 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q588
   have q985 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q981 q983 (@RankCircuits.Cash.Proof.ajs ℝ q9 q136 q984)
   have q986 := RankCircuits.Cash.Proof.preR q27 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q259)
   have q987 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q5 _ _ _ 64 q986) rfl
   have q988 := RankCircuits.Cash.Proof.preR q27 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q231)
   have q989 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q5 _ _ _ 64 q988) rfl
   let q990 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q614
   let q991 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q617
   have q992 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q987 q989 (@RankCircuits.Cash.Proof.ajs ℝ q9 q990 q991)
   have q993 := RankCircuits.Cash.Proof.preR q27 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q282)
   have q994 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q5 _ _ _ 64 q993) rfl
   have q995 := RankCircuits.Cash.Proof.preR q27 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q293)
   have q996 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q5 _ _ _ 64 q995) rfl
   have q997 := RankCircuits.Cash.Proof.preR q27 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q265)
   have q998 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q5 _ _ _ 64 q997) rfl
   have q999 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q5 _ _ _ 65 q55) rfl
   let q1000 := RankCircuits.Cash.Proof.pre q5 65 q58
   let q1001 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1000
   let q1002 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q646
   have q1003 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q999 q998 (@RankCircuits.Cash.Proof.ajs ℝ q9 q1001 q1002)
   let q1004 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q639
   let q1005 := RankCircuits.Cash.Proof.node q1002 q1001
   have q1006 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q996 q1003 (@RankCircuits.Cash.Proof.aj ℝ q9 q1004 q1005)
   let q1007 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q633
   let q1008 := RankCircuits.Cash.Proof.node q1004 q1005
   have q1009 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q994 q1006 (@RankCircuits.Cash.Proof.aj ℝ q9 q1007 q1008)
   have q1010 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q992 q1009 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q1011 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q985 q1010 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1012 := RankCircuits.Cash.Proof.preR q27 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q334)
   have q1013 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q5 _ _ _ 65 q1012) rfl
   have q1014 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q5 _ _ _ 65 q172) rfl
   let q1015 := RankCircuits.Cash.Proof.pre q5 65 q606
   let q1016 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1015
   have q1017 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1013 q1014 (@RankCircuits.Cash.Proof.ajs ℝ q9 q1016 q177)
   have q1018 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q5 _ _ _ 65 q213) rfl
   have q1019 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q5 _ _ _ 65 q105) rfl
   let q1020 := RankCircuits.Cash.Proof.pre q5 65 q109
   let q1021 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1020
   have q1022 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1018 q1019 (@RankCircuits.Cash.Proof.ajs ℝ q9 q218 q1021)
   let q1023 := RankCircuits.Cash.Proof.node q1021 q218
   have q1024 := @RankCircuits.Cash.Proof.ajs ℝ q9 (RankCircuits.Cash.Proof.node q177 q1016) q1023
   have q1025 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1017 q1022 q1024
   have q1026 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1011 q1025 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q1027 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q980 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q49 rfl) q1026
   let q1028 := RankCircuits.Cash.Proof.pre q5 65 RankCircuits.Cash.Proof.eps
   have q1029 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q9 q1028) rfl
   have q1030 := RankCircuits.Cash.Proof.preR q5 _ _ _ 65 (@RankCircuits.Cash.Proof.epsR ℝ q9 q606)
   have q1031 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q1030 rfl
   let q1032 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1028
   have q1033 := @RankCircuits.Cash.Proof.ajs ℝ q9 q1032 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1015)
   have q1034 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1029 q1031 q1033
   have q1035 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q1015 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1036 := @RankCircuits.Cash.Proof.left1 ℝ _ q177 q1016 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1015) RankCircuits.Cash.Proof.z q177 q1035 (@RankCircuits.Cash.Proof.azr ℝ q9 q177)
   have q1037 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1036 (@RankCircuits.Cash.Proof.aj ℝ q9 q1023 q177)
   let q1038 := RankCircuits.Cash.Proof.node q991 q990
   let q1039 := RankCircuits.Cash.Proof.node q1007 q1008
   let q1040 := RankCircuits.Cash.Proof.node q1032 q1038
   have q1041 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q9 q1038 q1032) (@RankCircuits.Cash.Proof.aj ℝ q9 q1039 q1040)
   let q1042 := RankCircuits.Cash.Proof.node q984 q136
   let q1043 := RankCircuits.Cash.Proof.node q1039 q1040
   have q1044 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1041 (@RankCircuits.Cash.Proof.aj ℝ q9 q1042 q1043)
   have q1045 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.node q1023 q177) (RankCircuits.Cash.Proof.node q1042 q1043)
   have q1046 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1037 q1044 q1045
   have q1047 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q1027 (RankCircuits.Cash.Proof.heqMul _ _ _ q679 q1034) q1046
   have q1048 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 1 64 q322) rfl
   have q1049 := RankCircuits.Cash.Proof.preB q5 _ _ _ 1 63 (@RankCircuits.Cash.Proof.epsL ℝ q9 q616)
   have q1050 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q1049 rfl
   have q1051 := RankCircuits.Cash.Proof.preB q5 _ _ _ 1 63 (@RankCircuits.Cash.Proof.epsL ℝ q9 q613)
   have q1052 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1051 rfl
   have q1053 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1050 q1052 (@RankCircuits.Cash.Proof.aj ℝ q9 q991 q990)
   have q1054 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1048 q1053 (@RankCircuits.Cash.Proof.aj ℝ q9 q1032 q1038)
   have q1055 := RankCircuits.Cash.Proof.preB q5 _ _ _ 1 63 (@RankCircuits.Cash.Proof.epsL ℝ q9 q638)
   have q1056 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q1055 rfl
   have q1057 := RankCircuits.Cash.Proof.preB q5 _ _ _ 1 64 (@RankCircuits.Cash.Proof.epsL ℝ q9 q58)
   have q1058 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1057 rfl
   have q1059 := RankCircuits.Cash.Proof.preB q5 _ _ _ 1 63 (@RankCircuits.Cash.Proof.epsL ℝ q9 q645)
   have q1060 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q1059 rfl
   have q1061 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1058 q1060 (@RankCircuits.Cash.Proof.ajs ℝ q9 q1001 q1002)
   have q1062 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1056 q1061 (@RankCircuits.Cash.Proof.aj ℝ q9 q1004 q1005)
   have q1063 := RankCircuits.Cash.Proof.preB q5 _ _ _ 1 63 (@RankCircuits.Cash.Proof.epsL ℝ q9 q632)
   have q1064 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1063 rfl
   have q1065 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1062 q1064 (@RankCircuits.Cash.Proof.ajs ℝ q9 q1008 q1007)
   have q1066 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1054 q1065 (@RankCircuits.Cash.Proof.ajs ℝ q9 q1040 q1039)
   have q1067 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q9 q134)
   have q1068 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1067 rfl
   have q1069 := RankCircuits.Cash.Proof.preB q5 _ _ _ 1 63 (@RankCircuits.Cash.Proof.epsL ℝ q9 q587)
   have q1070 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1069 rfl
   have q1071 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1070 q1068 (@RankCircuits.Cash.Proof.aj ℝ q9 q984 q136)
   have q1072 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1066 q1071 (@RankCircuits.Cash.Proof.ajs ℝ q9 q1043 q1042)
   have q1073 := RankCircuits.Cash.Proof.preB q5 _ _ _ 1 64 (@RankCircuits.Cash.Proof.epsL ℝ q9 q175)
   have q1074 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1073 rfl
   have q1075 := RankCircuits.Cash.Proof.preB q5 _ _ _ 1 64 (@RankCircuits.Cash.Proof.epsL ℝ q9 q216)
   have q1076 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1075 rfl
   have q1077 := RankCircuits.Cash.Proof.preB q5 _ _ _ 1 64 (@RankCircuits.Cash.Proof.epsL ℝ q9 q109)
   have q1078 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1077 rfl
   let q1079 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
   let q1080 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1079
   have q1081 := @RankCircuits.Cash.Proof.mulR ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q223) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q597) q1080 q218 q1021 q1023 q1076 q1078 (@RankCircuits.Cash.Proof.ajs ℝ q9 q218 q1021)
   have q1082 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1081 q1074 (@RankCircuits.Cash.Proof.aj ℝ q9 q1023 q177)
   have q1083 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1072 q1082 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q1084 := Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.ge _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q63 rfl) q1047 q1083
   have q1085 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q5 q616 q29 _ 63 62 (@RankCircuits.Cash.Proof.preB ℝ _ q27 q231 _ q231 1 1
     (@RankCircuits.Cash.Proof.epsR ℝ q9 q231))) rfl
   have q1086 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q5 q613 q29 _ 63 62 (@RankCircuits.Cash.Proof.preB ℝ _ q27 q259 _ q259 1 1
     (@RankCircuits.Cash.Proof.epsR ℝ q9 q259))) rfl
   let q1087 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q796
   let q1088 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q797
   have q1089 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1085 q1086 (@RankCircuits.Cash.Proof.ajs ℝ q9 q1087 q1088)
   have q1090 := RankCircuits.Cash.Proof.preB q5 _ _ _ 64 62 (@RankCircuits.Cash.Proof.epsL ℝ q9 q29)
   have q1091 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q1090 rfl
   let q1092 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 126 q29)
   have q1093 := @RankCircuits.Cash.Proof.ajs ℝ q9 q1092 (RankCircuits.Cash.Proof.node q1088 q1087)
   have q1094 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1091 q1089 q1093
   have q1095 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 64 62 q785) rfl
   have q1096 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q5 q645 q29 _ 63 62 (@RankCircuits.Cash.Proof.preB ℝ _ q27 q265 _ q265 1 1
     (@RankCircuits.Cash.Proof.epsR ℝ q9 q265))) rfl
   let q1097 := RankCircuits.Cash.Proof.pre q5 126 q781
   let q1098 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1097
   let q1099 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q817
   have q1100 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1095 q1096 (@RankCircuits.Cash.Proof.aj ℝ q9 q1098 q1099)
   have q1101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q5 q638 q29 _ 63 62 (@RankCircuits.Cash.Proof.preB ℝ _ q27 q293 _ q293 1 1
     (@RankCircuits.Cash.Proof.epsR ℝ q9 q293))) rfl
   let q1102 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q813
   let q1103 := RankCircuits.Cash.Proof.node q1098 q1099
   have q1104 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1101 q1100 (@RankCircuits.Cash.Proof.ajs ℝ q9 q1102 q1103)
   have q1105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q5 q632 q29 _ 63 62 (@RankCircuits.Cash.Proof.preB ℝ _ q27 q282 _ q282 1 1
     (@RankCircuits.Cash.Proof.epsR ℝ q9 q282))) rfl
   have q1106 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.node q1103 q1102) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q822)
   have q1107 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1104 q1105 q1106
   have q1108 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1094 q1107 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q1109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q5 q587 q29 _ 63 62 (@RankCircuits.Cash.Proof.preB ℝ _ q27 q278 _ q278 1 1
     (@RankCircuits.Cash.Proof.epsR ℝ q9 q278))) rfl
   have q1110 := RankCircuits.Cash.Proof.preB q27 _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q130)
   have q1111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preR q5 _ _ _ 62 q1110) rfl
   let q1112 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 62 q789)
   have q1113 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q830) q1112
   have q1114 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1109 q1111 q1113
   have q1115 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1108 q1114 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q1116 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 64 62 q835) rfl
   have q1117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 64 62 q833) rfl
   let q1118 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 126 q802)
   let q1119 := RankCircuits.Cash.Proof.pre q5 126 q804
   let q1120 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1119
   have q1121 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1116 q1117 (@RankCircuits.Cash.Proof.ajs ℝ q9 q1118 q1120)
   have q1122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 64 62 q840) rfl
   let q1123 := RankCircuits.Cash.Proof.node q1120 q1118
   let q1124 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 126 q811)
   have q1125 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1121 q1122 (@RankCircuits.Cash.Proof.aj ℝ q9 q1123 q1124)
   have q1126 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1115 q1125 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q1127 := Grains.Proof.pre_pos _ 62 _ (Grains.Proof.lower _ _ _ q19 q20) q49
   have q1128 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1084 (Grains.Proof.pos (⟨2, 0, 0⟩) _ q1127 rfl) q1126
   have q1129 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q830 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1130 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q830) q829 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q830) RankCircuits.Cash.Proof.z q829 q1129 (@RankCircuits.Cash.Proof.azl ℝ q9 q829)
   let q1131 := RankCircuits.Cash.Proof.node q843 q842
   have q1132 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1130 (@RankCircuits.Cash.Proof.aj ℝ q9 q1131 q829)
   let q1133 := RankCircuits.Cash.Proof.node q1131 q829
   have q1134 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1132 (@RankCircuits.Cash.Proof.aj ℝ q9 q1133 q1112)
   have q1135 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q822 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1136 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q817 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q1137 := @RankCircuits.Cash.Proof.right1 ℝ _ q1098 q1099 q818 RankCircuits.Cash.Proof.z q1098 q1136 (@RankCircuits.Cash.Proof.azr ℝ q9 q1098)
   have q1138 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q813 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q1139 := @RankCircuits.Cash.Proof.left1 ℝ _ q812 q814 q1102 RankCircuits.Cash.Proof.z q812 q1138 (@RankCircuits.Cash.Proof.azr ℝ q9 q812)
   let q1140 := RankCircuits.Cash.Proof.node q1098 q812
   have q1141 := @RankCircuits.Cash.Proof.both ℝ _ q818 q819 q1103 q1102 q1098 q812 q1140 q1137 q1139 (@RankCircuits.Cash.Proof.aj ℝ q9 q1098 q812)
   have q1142 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1141 q1135 (@RankCircuits.Cash.Proof.azr ℝ q9 q1140)
   have q1143 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q797 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1144 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q796 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q1145 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q797) (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ q796) q1088 q1087 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1143 q1144 q10
   let q1146 := RankCircuits.Cash.Proof.node q803 q806
   let q1147 := RankCircuits.Cash.Proof.node q1146 q1092
   have q1148 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1145 (@RankCircuits.Cash.Proof.aj ℝ q9 q1146 q1092) (@RankCircuits.Cash.Proof.azl ℝ q9 q1147)
   have q1149 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1142 q1148 (@RankCircuits.Cash.Proof.aj ℝ q9 q1140 q1147)
   have q1150 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1134 q1149 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q1151 := RankCircuits.Cash.Proof.node q791 q788
   let q1152 := RankCircuits.Cash.Proof.node q783 q1124
   have q1153 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q9 q783 q1124) (@RankCircuits.Cash.Proof.aj ℝ q9 q1152 q780)
   let q1154 := RankCircuits.Cash.Proof.node q1123 q1151
   let q1155 := RankCircuits.Cash.Proof.node q1152 q780
   have q1156 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q9 q1151 q1123) q1153 (@RankCircuits.Cash.Proof.aj ℝ q9 q1154 q1155)
   have q1157 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.node q1154 q1155) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1133 q1112) (RankCircuits.Cash.Proof.node q1140 q1147))
   have q1158 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1156 q1150 q1157
   have q1160 := RankCircuits.Cash.Proof.preB q27 _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsL ℝ q9 q64)
   have q1161 := RankCircuits.Cash.Proof.preB q5 _ _ _ 62 65 q1160
   have q1162 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q1161 rfl
   have q1163 := RankCircuits.Cash.Proof.preB q27 _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsL ℝ q9 q186)
   have q1164 := RankCircuits.Cash.Proof.preB q5 _ _ _ 62 65 q1163
   have q1165 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q1164 rfl
   have q1166 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1162 q1165 (@RankCircuits.Cash.Proof.ajs ℝ q9 q806 q803)
   have q1167 := RankCircuits.Cash.Proof.preB q5 _ _ _ 62 64 (@RankCircuits.Cash.Proof.epsR ℝ q9 q29)
   have q1168 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q1167 rfl
   have q1169 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1168 q1166 (@RankCircuits.Cash.Proof.ajs ℝ q9 q1092 q1146)
   have q1170 := RankCircuits.Cash.Proof.preB q27 _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsL ℝ q9 q141)
   have q1171 := RankCircuits.Cash.Proof.preB q5 _ _ _ 62 63 q1170
   have q1172 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) (⟨0, 10, 0⟩) q1171 rfl
   have q1173 := RankCircuits.Cash.Proof.preB q27 _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsL ℝ q9 q12)
   have q1174 := RankCircuits.Cash.Proof.preB q5 _ _ _ 62 64 q1173
   have q1175 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q1174 rfl
   have q1176 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1172 q1175 (@RankCircuits.Cash.Proof.ajs ℝ q9 q812 q1098)
   have q1177 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1169 q1176 (@RankCircuits.Cash.Proof.ajs ℝ q9 q1147 q1140)
   have q1178 := RankCircuits.Cash.Proof.preB q5 _ _ _ 62 63 q1163
   have q1179 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) q1178 rfl
   have q1180 := RankCircuits.Cash.Proof.preB q5 _ _ _ 62 63 q1160
   have q1181 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) q1180 rfl
   have q1182 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1179 q1181 (@RankCircuits.Cash.Proof.ajs ℝ q9 q838 q837)
   have q1183 := RankCircuits.Cash.Proof.preB q5 _ _ _ 62 65 q1170
   have q1184 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q1183 rfl
   have q1185 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1182 q1184 (@RankCircuits.Cash.Proof.aj ℝ q9 q843 q842)
   have q1186 := RankCircuits.Cash.Proof.preB q27 _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsL ℝ q9 q244)
   have q1187 := RankCircuits.Cash.Proof.preB q5 _ _ _ 62 63 q1186
   have q1188 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) q1187 rfl
   have q1189 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1185 q1188 (@RankCircuits.Cash.Proof.aj ℝ q9 q1131 q829)
   have q1190 := RankCircuits.Cash.Proof.preB q27 _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsL ℝ q9 q130)
   have q1191 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preL q5 _ _ _ 62 q1190) (@Eq.refl Bool true)
   have q1192 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1189 q1191 (@RankCircuits.Cash.Proof.aj ℝ q9 q1133 q1112)
   have q1193 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1177 q1192 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q1194 := RankCircuits.Cash.Proof.preB q5 _ _ _ 62 64 q1163
   have q1195 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q1194 rfl
   have q1196 := RankCircuits.Cash.Proof.preB q5 _ _ _ 62 64 q1160
   have q1197 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q1196 rfl
   have q1198 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1195 q1197 (@RankCircuits.Cash.Proof.ajs ℝ q9 q1118 q1120)
   have q1199 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 62 1 q1190) rfl
   have q1200 := RankCircuits.Cash.Proof.preB q5 _ _ _ 62 63 q1173
   have q1201 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) (⟨0, 10, 0⟩) q1200 rfl
   have q1202 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1199 q1201 (@RankCircuits.Cash.Proof.aj ℝ q9 q791 q788)
   have q1203 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1198 q1202 (@RankCircuits.Cash.Proof.aj ℝ q9 q1123 q1151)
   have q1204 := RankCircuits.Cash.Proof.preB q5 _ _ _ 62 64 q1170
   have q1205 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q1204 rfl
   have q1206 := RankCircuits.Cash.Proof.preB q5 _ _ _ 62 65 q1173
   have q1207 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q1206 rfl
   have q1208 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1205 q1207 (@RankCircuits.Cash.Proof.ajs ℝ q9 q1124 q783)
   have q1209 := RankCircuits.Cash.Proof.preB q5 _ _ _ 62 65 (@RankCircuits.Cash.Proof.epsR ℝ q9 q29)
   have q1210 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q1209 rfl
   have q1211 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1208 q1210 (@RankCircuits.Cash.Proof.aj ℝ q9 q1152 q780)
   have q1212 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1203 q1211 (@RankCircuits.Cash.Proof.aj ℝ q9 q1154 q1155)
   have q1213 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1193 q1212 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q1215 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q217 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q1216 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1020
   have q1217 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1215 (@RankCircuits.Cash.Proof.azr ℝ q9 q1216)
   let q1218 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q757
   have q1219 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1217 (@RankCircuits.Cash.Proof.aj ℝ q9 q1218 q1216)
   let q1220 := RankCircuits.Cash.Proof.node q1218 q1216
   let q1221 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q660
   have q1222 := @RankCircuits.Cash.Proof.aj ℝ q9 q1220 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ q178) q1221)
   have q1223 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1219 q1222
   have q1224 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q219 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
   let q1225 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 63 q109)
   have q1226 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1224 (@RankCircuits.Cash.Proof.azl ℝ q9 q1225)
   let q1227 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q176
   have q1228 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1226 (@RankCircuits.Cash.Proof.aj ℝ q9 q1225 q1227)
   let q1229 := RankCircuits.Cash.Proof.node q1225 q1227
   let q1230 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 63 q590)
   have q1231 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1228 (@RankCircuits.Cash.Proof.aj ℝ q9 q1229 q1230)
   let q1232 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q134
   have q1233 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.node q1229 q1230) q1232
   have q1234 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1231 q1233
   have q1235 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1223 q1234 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1236 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q223 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1237 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q597
   have q1238 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1236 (@RankCircuits.Cash.Proof.azl ℝ q9 q1237)
   let q1239 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q135) (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ (RankCircuits.Cash.Proof.pre q5 63 q58))
   have q1240 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1238 (@RankCircuits.Cash.Proof.aj ℝ q9 q1237 q1239)
   let q1241 := RankCircuits.Cash.Proof.node q1237 q1239
   let q1242 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1000
   let q1243 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1028
   have q1244 := @RankCircuits.Cash.Proof.aj ℝ q9 q1241 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q182) q1242) q1243)
   have q1245 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1240 q1244
   have q1246 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1235 q1245 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1248 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q176 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1249 := @RankCircuits.Cash.Proof.right1 ℝ _ q1225 q1227 q177 RankCircuits.Cash.Proof.z q1225 q1248 (@RankCircuits.Cash.Proof.azr ℝ q9 q1225)
   let q1250 := RankCircuits.Cash.Proof.node q1225 q1230
   have q1251 := @RankCircuits.Cash.Proof.right0 ℝ _ q1229 q1230 q177 q1225 q1250 q1249 (@RankCircuits.Cash.Proof.aj ℝ q9 q1225 q1230)
   have q1252 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1251 (@RankCircuits.Cash.Proof.aj ℝ q9 q1250 q1232)
   have q1253 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q178 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
   have q1254 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ q178) q1221 q179 RankCircuits.Cash.Proof.z q1221 q1253 (@RankCircuits.Cash.Proof.azl ℝ q9 q1221)
   have q1255 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1254 (@RankCircuits.Cash.Proof.aj ℝ q9 q1220 q1221)
   have q1256 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.node q1220 q1221) (RankCircuits.Cash.Proof.node q1250 q1232)
   have q1257 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1255 q1252 q1256
   have q1258 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q182 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1259 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q182) q1242 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q182) RankCircuits.Cash.Proof.z q1242 q1258 (@RankCircuits.Cash.Proof.azl ℝ q9 q1242)
   have q1260 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1259 (@RankCircuits.Cash.Proof.aj ℝ q9 q1242 q1243)
   let q1261 := RankCircuits.Cash.Proof.node q1242 q1243
   have q1262 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1260 (@RankCircuits.Cash.Proof.aj ℝ q9 q1241 q1261)
   have q1263 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1257 q1262 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1265 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 64 63 q785) rfl
   have q1266 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q776 rfl
   have q1267 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 65 63 q833) rfl
   let q1268 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q779
   let q1269 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q5 128 q804)
   have q1270 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1266 q1267 (@RankCircuits.Cash.Proof.aj ℝ q9 q1268 q1269)
   let q1271 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q782
   have q1272 := @RankCircuits.Cash.Proof.ajs ℝ q9 (RankCircuits.Cash.Proof.node q1268 q1269) q1271
   have q1273 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1270 q1265 q1272
   have q1274 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 63 63 q833) rfl
   have q1275 := RankCircuits.Cash.Proof.preB q27 _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q244)
   have q1276 := RankCircuits.Cash.Proof.preB q5 _ _ _ 63 63 q1275
   have q1277 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) q1276 rfl
   let q1278 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q1119
   let q1279 := RankCircuits.Cash.Proof.pre q5 126 q828
   let q1280 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q1279
   have q1281 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1274 q1277 (@RankCircuits.Cash.Proof.ajs ℝ q9 q1278 q1280)
   have q1282 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preR q5 _ _ _ 63 q1110) rfl
   have q1283 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.node q1280 q1278) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q790)
   have q1284 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1281 q1282 q1283
   have q1285 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1273 q1284 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q1286 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 64 63 q833) rfl
   have q1287 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 1 63 q1110) rfl
   have q1288 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 63 63 q785) rfl
   let q1289 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q5 64 q789)
   let q1290 := RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ q1097
   have q1291 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1287 q1288 (@RankCircuits.Cash.Proof.ajs ℝ q9 q1289 q1290)
   let q1292 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q805
   have q1293 := @RankCircuits.Cash.Proof.ajs ℝ q9 q1292 (RankCircuits.Cash.Proof.node q1290 q1289)
   have q1294 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1286 q1291 q1293
   have q1295 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 65 63 q785) rfl
   have q1296 := RankCircuits.Cash.Proof.preB q5 _ _ _ 65 63 (@RankCircuits.Cash.Proof.epsL ℝ q9 q29)
   have q1297 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q1296 rfl
   let q1298 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q5 128 q781)
   let q1299 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q5 128 q29)
   have q1300 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1295 q1297 (@RankCircuits.Cash.Proof.aj ℝ q9 q1298 q1299)
   have q1301 := @RankCircuits.Cash.Proof.ajs ℝ q9 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1290 q1289) q1292) (RankCircuits.Cash.Proof.node q1298 q1299)
   have q1302 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1294 q1300 q1301
   have q1303 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1285 q1302 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1305 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q9 (we a)) (@RankCircuits.Cash.Proof.normMul ℝ _ q5 q343 q1080 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q9 q5) q331
     (@RankCircuits.Cash.Proof.mulR ℝ _ q335 q333 q1080 q873 q870 _ q865 q867 (@RankCircuits.Cash.Proof.aj ℝ _ q873 q870))) (@RankCircuits.Cash.Proof.ajs ℝ _ q13 _)
   have q1306 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q244 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1307 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q9 s.err) q1306
   have q1308 := RankCircuits.Cash.Proof.normSub (we a + q5 * q7) _ _ _ _ q1305 q1307 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q1309 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q1308 (err e)
   have q1310 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q464 rfl
   have q1311 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q540 rfl
   have q1312 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q941 q945 (@RankCircuits.Cash.Proof.aj ℝ q9 q950 q948)
   let q1313 := RankCircuits.Cash.Proof.node q950 q948
   let q1314 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q543
   have q1315 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1312 q1311 (@RankCircuits.Cash.Proof.aj ℝ q9 q1313 q1314)
   let q1316 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q467
   have q1317 := @RankCircuits.Cash.Proof.aj ℝ q9 q1316 (RankCircuits.Cash.Proof.node q1313 q1314)
   have q1318 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1310 q1315 q1317
   have q1319 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1309 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q454 rfl) q1318
   have q1320 := @RankCircuits.Cash.Proof.left1 ℝ _ q950 q948 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q947) RankCircuits.Cash.Proof.z q950 q971 (@RankCircuits.Cash.Proof.azr ℝ q9 q950)
   have q1321 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1320 (@RankCircuits.Cash.Proof.aj ℝ q9 q950 q1314)
   have q1322 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.node q968 q1316) (RankCircuits.Cash.Proof.node q950 q1314)
   have q1323 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q9 q1316 q968) q1321 q1322
   have q1324 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q1319 (RankCircuits.Cash.Proof.heqMul _ _ _ q561 q970) q1323
   have q1325 := RankCircuits.Cash.Proof.preR q27 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q9 q244)
   have q1326 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q5 _ _ _ 64 q1325) rfl
   let q1327 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q591
   have q1328 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q981 q1326 (@RankCircuits.Cash.Proof.ajs ℝ q9 q136 q1327)
   have q1329 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q5 _ _ _ 64 q55) rfl
   let q1330 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q660
   have q1331 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1013 q1329 (@RankCircuits.Cash.Proof.ajs ℝ q9 q1016 q1330)
   let q1332 := RankCircuits.Cash.Proof.node q1327 q136
   have q1333 := @RankCircuits.Cash.Proof.ajs ℝ q9 q1332 (RankCircuits.Cash.Proof.node q1330 q1016)
   have q1334 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1328 q1331 q1333
   have q1335 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q1324 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q49 rfl) q1334
   have q1336 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q1335 (RankCircuits.Cash.Proof.heqMul _ _ _ q679 q1034) (@RankCircuits.Cash.Proof.both ℝ _ _ q1332 _ q1032 q1330 _ _
     (@RankCircuits.Cash.Proof.left1 ℝ _ q1330 q1016 _ _ q1330 q1035 (@RankCircuits.Cash.Proof.azr ℝ _ q1330)) (@RankCircuits.Cash.Proof.aj ℝ _ q1332 q1032) (@RankCircuits.Cash.Proof.aj ℝ _ q1330 _))
   have q1337 := RankCircuits.Cash.Proof.preB q5 _ _ _ 1 63 (@RankCircuits.Cash.Proof.epsL ℝ q9 q590)
   have q1338 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q1337 rfl
   have q1339 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1338 q1068 (@RankCircuits.Cash.Proof.aj ℝ q9 q1327 q136)
   have q1340 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1048 q1339 (@RankCircuits.Cash.Proof.ajs ℝ q9 q1032 q1332)
   have q1341 := RankCircuits.Cash.Proof.preB q5 _ _ _ 1 63 (@RankCircuits.Cash.Proof.epsL ℝ q9 q58)
   have q1342 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1341 rfl
   have q1343 := @RankCircuits.Cash.Proof.ajs ℝ q9 (RankCircuits.Cash.Proof.node q1332 q1032) q1330
   have q1344 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1340 q1342 q1343
   have q1345 := Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.ge _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q63 rfl) q1336 q1344
   have q1346 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) q776 rfl
   have q1347 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (RankCircuits.Cash.Proof.preR q5 _ _ _ 63 q1110) rfl
   have q1348 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) q1276 rfl
   let q1349 := RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ q1279
   let q1350 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q790
   have q1351 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1348 q1347 (@RankCircuits.Cash.Proof.aj ℝ q9 q1349 q1350)
   let q1352 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q779
   let q1353 := RankCircuits.Cash.Proof.node q1349 q1350
   have q1354 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1346 q1351 (@RankCircuits.Cash.Proof.ajs ℝ q9 q1352 q1353)
   have q1355 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 63 63 q785) rfl
   have q1356 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.node q1353 q1352) (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q1097)
   have q1357 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1354 q1355 q1356
   have q1358 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1345 (Grains.Proof.pos (⟨10, 0, 0⟩) _ q159 rfl) q1357
   have q1359 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q1279 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
   have q1360 := @RankCircuits.Cash.Proof.left0 ℝ _ q1280 q1278 q1349 RankCircuits.Cash.Proof.z q1278 q1359 (@RankCircuits.Cash.Proof.azl ℝ q9 q1278)
   have q1361 := @RankCircuits.Cash.Proof.aLeaf ℝ q9 q790 (⟨2, 0, 0⟩) (⟨10, 0, 0⟩) (⟨12, 0, 0⟩) rfl
   let q1362 := RankCircuits.Cash.Proof.leaf ⟨12, 0, 0⟩ q790
   have q1363 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1360 q1361 (@RankCircuits.Cash.Proof.aj ℝ q9 q1278 q1362)
   have q1364 := @RankCircuits.Cash.Proof.aLeaf ℝ q9 q779 (⟨2, 0, 0⟩) (⟨10, 0, 0⟩) (⟨12, 0, 0⟩) rfl
   let q1365 := RankCircuits.Cash.Proof.leaf ⟨12, 0, 0⟩ q779
   have q1366 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1364 (@RankCircuits.Cash.Proof.aj ℝ q9 q1365 q1269)
   let q1367 := RankCircuits.Cash.Proof.node q1365 q1269
   have q1368 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1366 (@RankCircuits.Cash.Proof.aj ℝ q9 q1271 q1367)
   have q1369 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.node q1278 q1362) (RankCircuits.Cash.Proof.node q1271 q1367)
   have q1370 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1363 q1368 q1369
   have q1371 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q1097 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
   have q1372 := @RankCircuits.Cash.Proof.left0 ℝ _ q1290 q1289 (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q1097) RankCircuits.Cash.Proof.z q1289 q1371 (@RankCircuits.Cash.Proof.azl ℝ q9 q1289)
   have q1373 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1372 (@RankCircuits.Cash.Proof.aj ℝ q9 q1289 q1292)
   have q1374 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.node q1298 q1299) (RankCircuits.Cash.Proof.node q1289 q1292)
   have q1375 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1373 q1374
   have q1376 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1370 q1375 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1378 := RankCircuits.Cash.Proof.preB q5 _ _ _ 63 64 q1173
   have q1379 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q1378 rfl
   have q1380 := RankCircuits.Cash.Proof.preB q5 _ _ _ 63 64 (@RankCircuits.Cash.Proof.epsR ℝ q9 q29)
   have q1381 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨12, 0, 0⟩) (⟨12, 0, 0⟩) q1380 rfl
   have q1382 := RankCircuits.Cash.Proof.preB q5 _ _ _ 63 65 q1160
   have q1383 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q1382 rfl
   have q1384 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1381 q1383 (@RankCircuits.Cash.Proof.aj ℝ q9 q1365 q1269)
   have q1385 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1384 q1379 (@RankCircuits.Cash.Proof.ajs ℝ q9 q1367 q1271)
   have q1386 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨12, 0, 0⟩) (⟨12, 0, 0⟩) (RankCircuits.Cash.Proof.preL q5 _ _ _ 63 q1190) rfl
   have q1387 := RankCircuits.Cash.Proof.preB q5 _ _ _ 63 63 q1160
   have q1388 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) q1387 rfl
   have q1389 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1388 q1386 (@RankCircuits.Cash.Proof.aj ℝ q9 q1278 q1362)
   have q1390 := @RankCircuits.Cash.Proof.ajs ℝ q9 (RankCircuits.Cash.Proof.node q1271 q1367) (RankCircuits.Cash.Proof.node q1278 q1362)
   have q1391 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1385 q1389 q1390
   have q1392 := RankCircuits.Cash.Proof.preB q5 _ _ _ 63 64 q1160
   have q1393 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q1392 rfl
   have q1394 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 63 1 q1190) rfl
   have q1395 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1393 q1394 (@RankCircuits.Cash.Proof.ajs ℝ q9 q1292 q1289)
   have q1396 := RankCircuits.Cash.Proof.preB q5 _ _ _ 63 65 q1173
   have q1397 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q1396 rfl
   have q1398 := RankCircuits.Cash.Proof.preB q5 _ _ _ 63 65 (@RankCircuits.Cash.Proof.epsR ℝ q9 q29)
   have q1399 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q1398 rfl
   have q1400 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1397 q1399 (@RankCircuits.Cash.Proof.aj ℝ q9 q1298 q1299)
   have q1401 := @RankCircuits.Cash.Proof.ajs ℝ q9 (RankCircuits.Cash.Proof.node q1289 q1292) (RankCircuits.Cash.Proof.node q1298 q1299)
   have q1402 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1395 q1400 q1401
   have q1403 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1391 q1402 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1405 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q134 (⟨0, 12, 0⟩) (⟨12, 0, 0⟩) rfl
   have q1406 := @RankCircuits.Cash.Proof.right1 ℝ _ q1225 (RankCircuits.Cash.Proof.leaf ⟨12, 0, 0⟩ q134) (RankCircuits.Cash.Proof.leaf ⟨0, 12, 0⟩ q134) RankCircuits.Cash.Proof.z q1225 q1405 (@RankCircuits.Cash.Proof.azr ℝ q9 q1225)
   let q1407 := RankCircuits.Cash.Proof.leaf ⟨12, 0, 0⟩ q757
   let q1408 := RankCircuits.Cash.Proof.node q1407 q1216
   let q1409 := RankCircuits.Cash.Proof.node q1408 q1221
   have q1410 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1406 (@RankCircuits.Cash.Proof.aj ℝ q9 q1409 q1225)
   have q1411 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q135 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1412 := @RankCircuits.Cash.Proof.right1 ℝ _ q1237 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q135) q136 RankCircuits.Cash.Proof.z q1237 q1411 (@RankCircuits.Cash.Proof.azr ℝ q9 q1237)
   have q1413 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1412 (@RankCircuits.Cash.Proof.aj ℝ q9 q1237 q1261)
   have q1414 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.node q1409 q1225) (RankCircuits.Cash.Proof.node q1237 q1261)
   have q1415 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1410 q1413 q1414
   have q1417 := RankCircuits.Cash.Proof.preB q5 _ _ _ 63 1 (@RankCircuits.Cash.Proof.epsL ℝ q9 q109)
   have q1418 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q1417 rfl
   have q1419 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 63 2 q322) rfl
   have q1420 := RankCircuits.Cash.Proof.preB q5 _ _ _ 63 2 (@RankCircuits.Cash.Proof.epsL ℝ q9 q58)
   have q1421 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q1420 rfl
   have q1422 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1421 q1419 (@RankCircuits.Cash.Proof.aj ℝ q9 q1242 q1243)
   have q1423 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1418 q1422 (@RankCircuits.Cash.Proof.aj ℝ q9 q1237 q1261)
   have q1424 := RankCircuits.Cash.Proof.preB q5 _ _ _ 63 1 (@RankCircuits.Cash.Proof.epsL ℝ q9 q58)
   have q1425 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q1424 rfl
   have q1426 := RankCircuits.Cash.Proof.preB q5 _ _ _ 63 2 (@RankCircuits.Cash.Proof.epsL ℝ q9 q109)
   have q1427 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q1426 rfl
   have q1428 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨12, 0, 0⟩) (⟨12, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 63 1 q322) rfl
   let q1429 := RankCircuits.Cash.Proof.leaf ⟨12, 0, 0⟩ q1079
   have q1430 := @RankCircuits.Cash.Proof.mulR ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q111) q1429 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 63 RankCircuits.Cash.Proof.eps)) q1216 q1407 q1408 q1427 q1428
     (@RankCircuits.Cash.Proof.ajs ℝ q9 q1216 q1407)
   have q1431 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1425 q1430 (@RankCircuits.Cash.Proof.ajs ℝ q9 q1221 q1408)
   have q1432 := RankCircuits.Cash.Proof.preL q5 _ _ _ 63 (@RankCircuits.Cash.Proof.epsL ℝ q9 q109)
   have q1433 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) q1432 rfl
   have q1434 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1433 q1431 (@RankCircuits.Cash.Proof.ajs ℝ q9 q1225 q1409)
   have q1435 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1423 q1434 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q1437 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q109 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
   have q1438 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q111 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1439 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q111) q1429 q112 RankCircuits.Cash.Proof.z q1429 q1438 (@RankCircuits.Cash.Proof.azl ℝ q9 q1429)
   let q1440 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q59
   have q1441 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1439 (@RankCircuits.Cash.Proof.aj ℝ q9 q1440 q1429)
   let q1442 := RankCircuits.Cash.Proof.node q1440 q1429
   have q1443 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1437 q1441 (@RankCircuits.Cash.Proof.azl ℝ q9 q1442)
   have q1444 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q114 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1445 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q5 2 q58)
   let q1446 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q5 2 RankCircuits.Cash.Proof.eps)
   let q1447 := RankCircuits.Cash.Proof.node q1445 q1446
   have q1448 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1444 (@RankCircuits.Cash.Proof.azl ℝ q9 q1447)
   have q1449 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1448 q1443 (@RankCircuits.Cash.Proof.aj ℝ q9 q1447 q1442)
   have q1451 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨12, 0, 0⟩) (⟨12, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q9 q1079) rfl
   have q1452 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q9 q58)
   have q1453 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q1452 rfl
   have q1454 := @RankCircuits.Cash.Proof.mulR ℝ _ (RankCircuits.Cash.Proof.leaf ⟨12, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q58) q1080 q1429 q1440 q1442 q1451 q1453
     (@RankCircuits.Cash.Proof.ajs ℝ q9 q1429 q1440)
   have q1455 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 1 1 q322) rfl
   have q1456 := RankCircuits.Cash.Proof.preB q5 _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsL ℝ q9 q58)
   have q1457 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q1456 rfl
   have q1458 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1457 q1455 (@RankCircuits.Cash.Proof.aj ℝ q9 q1445 q1446)
   have q1459 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1454 q1458 (@RankCircuits.Cash.Proof.ajs ℝ q9 q1442 q1447)
   have q1462 := Grains.Proof.step _ _ _ q19 q20 0 1 _ 1 _ _ (Grains.Proof.nil q5) rfl
   have q1463 := Grains.Proof.step _ _ _ q18 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 32 RankCircuits.Cash.Proof.eps q1079 q1462 rfl
   have q1464 := Grains.Proof.step _ _ _ q17 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 1024 RankCircuits.Cash.Proof.eps q1079 q1463 rfl
   have q1465 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q16 0 0 _ 1024 RankCircuits.Cash.Proof.eps q1079 q1464 rfl
   have q1466 := Grains.Proof.repay 1000000 1024 13 RankCircuits.Cash.Proof.eps q1079 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
     ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q1080) (Grains.Proof.b_one 1000000 rfl) q1465 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ q1080)
   have q1467 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨3, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 12, 0⟩) q322 rfl
   have q1468 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨3, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q9 q1079) rfl
   have q1469 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.leaf ⟨0, 12, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
     ⟨3, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q1079)
   have q1470 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1467 q1468 q1469
   have q1471 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1466 q119 q1470
   have q1472 := Grains.Proof.pos (⟨249999999999999999999999999999999999999999999999999999999999999999999999999997, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q63 rfl
   have q1473 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.leaf ⟨0, 12, 0⟩ RankCircuits.Cash.Proof.eps) q1080
   have q1474 := @RankCircuits.Cash.Proof.aLeaf ℝ q9 q1079 (⟨3, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨249999999999999999999999999999999999999999999999999999999999999999999999999997, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q1475 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1474 q1473
   have q1476 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q1471 q1472 q1475
   have q1478 := fun (q1 : ¬2 * q2 - s.rate - (wr k + wr i) + 10 * (s.err + (we k + we i)) ≤ 2 * Db.diff w.q a b - wr a - wr b + 10 * q3 + (2 * Db.minusK w.q b k + 2 * w.wire b i - wr b - wr k - wr i - 2 * Db.proj alt.q b) + q8) =>
     have q453 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q452 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q547 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q453 (Grains.Proof.pos
     (⟨1, 0, 0⟩) _ q454 rfl) q546 :); have q584 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q547 (RankCircuits.Cash.Proof.heqMul _ _ _ q561 q569) q583 :);
     have q668 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q584 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q49 rfl) q667 :); have q690 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q668
     (RankCircuits.Cash.Proof.heqMul _ _ _ q679 q675) q689 :); have q746 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q227 rfl) q690 q745 :);
     have q775 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q746 q755 q774 :); have q848 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q775 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q159 rfl) q847 :);
     have q1159 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q848 q1128 q1158 :); have q1214 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos
     (⟨1, 0, 0⟩) _ q1127 rfl) q1159 q1213 :); have q1247 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q226 q1214 q1246 :);
     have q1264 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q185 q1247 q1263 :); have q1304 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q1264
     (Grains.Proof.pos (⟨1, 0, 0⟩) _ q159 rfl) q1303 :); have q1377 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q1304 q1358 q1376 :);
     have q1404 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q159 rfl) q1377 q1403 :); have q1416 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q140 q1404 q1415 :);
     have q1436 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q118 rfl) q1416 q1435 :); have q1450 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q117 q1436 q1449 :);
     have q1460 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q63 rfl) q1450 q1459 :); have q1461 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q62 q1460
     (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q58 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
     (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q59 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
     have q1477 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q1461 q1476 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q1080 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _
     (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q1079 _ _ (@Eq.refl Bool true)) q10) :); (RankCircuits.Cash.Proof.hfalse q1477 :)
   exact Classical.byContradiction q1478)

namespace Sound

variable (hw : Sound E w)
include hw

theorem proj_empty (a : Bundle P.W (α.prod (.empty _))) (h : w.Has a.slots) :
    w.q.proj a = 0 :=
  (hw.cold_same (a.proj_empty 1)).trans ((hw.core a.ctx h).zero none)

theorem risk_stub (a b : Bundle P.W α) (h : w.Has a.slots) :
    w.risk a.stub b (.nil _) ≤ w.delta a b := by
  have g : w.q.minusK a.stub b = w.q.diff a b :=
    hw.cold_same (a.minusK_stub b)
  unfold risk delta
  rw [g,wr_nil,show wr a.stub = wr a from rfl]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q8 := fun (q1 : ¬2 * Db.diff w.q a b + 2 * w.wire (Bundle.stub a) (Bundle.nil (W P)) - wr a - wr b - 0 ≤ 2 * Db.diff w.q a b - wr a - wr b + 10 * (we a + we b)) => have q3 : (0 : ℝ) ≤ (we a) := ((@we_nn P α a) :);
     have q4 : (0 : ℝ) ≤ (we b) := ((@we_nn P α b) :); have q5 : ((w.wire (Bundle.stub a) (Bundle.nil (W P))) : ℝ) ≤ 0 := ((@wire_nil _ _ _ hw α (Bundle.stub a) h) :);
     have q6 : ((2 * Db.diff w.q a b - wr a - wr b + 10 * (we a + we b)) : ℝ) < (2 * Db.diff w.q a b + 2 * w.wire (Bundle.stub a) (Bundle.nil (W P)) - wr a - wr b - 0) := ((not_le.mp q1) :);
     (lt_irrefl _ (by linear_combination q3 + q4 + (1 / 5) * q5 + (1 / 10) * q6 : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q8)

/-- Subadditivity of discrepancy. -/
theorem delta_pi {X : ι → Shape P.g} (a b : ∀ j, Bundle P.W (X j))
    (h : w.Has ((Bundle.pi a).slots.prod (Bundle.pi b).slots)) :
    w.delta (.pi a) (.pi b) ≤ ∑ j, w.delta (a j) (b j) := by
  let same := Bundle.diff_pi (P := Clock.dry) a b
  have g : w.q.diff (.pi a) (.pi b) ≤ ∑ j, w.q.diff (a j) (b j) :=
    (hw.cold_same same).trans_le (hw.cold_pi _ (h.of_bag
      (by rw [← same.bag,Bundle.slots_diff])))
  simp only [delta,wr_pi,we_pi,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := @Finite.of_fintype ι qi1
   have q6 := fun (q1 : ¬2 * Db.diff w.q (Bundle.pi a) (Bundle.pi b) - ∑ i, wr (a i) - ∑ i, wr (b i) + 10 * (∑ i, we (a i) + ∑ i, we (b i)) ≤ 2 * ∑ i, Db.diff w.q (a i) (b i) - ∑ i, wr (a i) - ∑ i, wr (b i) + 10 * (∑ i, we (a i) + ∑ i, we
     (b i))) => have q3 : ((Db.diff w.q (Bundle.pi a) (Bundle.pi b)) : ℝ) ≤ (∑ i, Db.diff w.q (a i) (b i)) := (g :);
     have q4 : ((2 * ∑ i, Db.diff w.q (a i) (b i) - ∑ i, wr (a i) - ∑ i, wr (b i) + 10 * (∑ i, we (a i) + ∑ i, we (b i))) : ℝ) < (2 * Db.diff w.q (Bundle.pi a) (Bundle.pi b) - ∑ i, wr (a i) - ∑ i, wr (b i) + 10 * (∑ i, we (a i) + ∑ i, we
       (b i))) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q3 + (1 / 2) * q4 : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q6)

variable {K I : ι → Shape P.g} (b : ∀ j, Bundle P.W ((K j).prod (I j)))
  (k : ∀ j, Bundle P.W (K j)) (i : ∀ j, Bundle P.W (I j))

/-- Risk subadditive for batch of splits. -/
theorem risk_pi
    (h : w.Has ((Bundle.fuse b).slots.prod ((Bundle.pi k).prod (Bundle.pi i)).slots)) :
    w.risk (.fuse b) (.pi k) (.pi i) ≤ ∑ j, w.risk (b j) (k j) (i j) := by
  rw [Bundle.slots_prod] at h
  let same := Bundle.minusK_fuse (P := Clock.dry) b k
  have g : w.q.minusK (.fuse b) (.pi k) ≤ ∑ j, w.q.minusK (b j) (k j) :=
    (hw.cold_same same).trans_le (hw.cold_pi _ (h.sub (by
      rw [← same.bag,Bundle.slots_minusK]
      simp only [SlotList.bag_prod]
      exact add_le_add le_rfl le_self_add)))
  have t := hw.wire_pi b i (h.sub (by
    simp only [SlotList.bag_prod]; exact add_le_add le_rfl le_add_self))
  simp only [risk,show wr (.fuse b) = wr (.pi b) from rfl,wr_pi,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q3 := @Finite.of_fintype ι qi1
   have q8 := fun (q1 : ¬2 * Db.minusK w.q (Bundle.fuse b) (Bundle.pi k) + 2 * w.wire (Bundle.fuse b) (Bundle.pi i) - ∑ i, wr (b i) - ∑ i, wr (k i) - ∑ i_1, wr (i i_1) ≤ 2 * ∑ i, Db.minusK w.q (b i) (k i) + 2 * ∑ i_1, w.wire (b i_1)
     (i i_1) - ∑ i, wr (b i) - ∑ i, wr (k i) - ∑ i_1, wr (i i_1)) => have q4 : ((Db.minusK w.q (Bundle.fuse b) (Bundle.pi k)) : ℝ) ≤ (∑ i, Db.minusK w.q (b i) (k i)) := (g :);
     have q5 : ((2 * ∑ i, Db.minusK w.q (b i) (k i) + 2 * ∑ i_1, w.wire (b i_1) (i i_1) - ∑ i, wr (b i) - ∑ i, wr (k i) - ∑ i_1, wr (i i_1)) : ℝ) < (2 * Db.minusK w.q (Bundle.fuse b) (Bundle.pi k) + 2 * w.wire (Bundle.fuse b)
       (Bundle.pi i) - ∑ i, wr (b i) - ∑ i, wr (k i) - ∑ i_1, wr (i i_1)) := ((not_le.mp q1) :); have q6 : ((w.wire (Bundle.fuse b) (Bundle.pi i)) : ℝ) ≤ (∑ i_1, w.wire (b i_1) (i i_1)) := (t :);
     (lt_irrefl _ (by linear_combination q4 + (1 / 2) * q5 + q6 : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q8)

end Sound
end OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
