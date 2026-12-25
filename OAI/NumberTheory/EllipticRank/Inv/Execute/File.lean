-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.Lock.ClaimBatch

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E}

namespace Bill
variable {ι : Type} [Fintype ι] (b : ι → P.Bill)

/-- Merge into one flat bill on the combined targets. -/
@[implicit_reducible] def file : P.Bill where
  coupons := .pi fun j => (b j).coupons
  accept := (SlotList.all_pi ..).mpr (fun j => (b j).accept)
  target := (Bundle.pi fun j => (b j).target).turn {
    toFun u k := u k.1 k.2
    invFun v j k := v ⟨j,k⟩
    left_inv _ := rfl
    right_inv _ := rfl
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

theorem file_length : (file b).coupons.size = ∑ j, (b j).coupons.size :=
  SlotList.size_pi _

theorem file_S :
    (file b).ticket.S = ∑ j, (b j).ticket.S :=
  SlotList.total_pi (fun j => (b j).coupons) Coupon.S

theorem file_fee : (file b).fee = ∑ j, (b j).fee :=
  SlotList.total_pi ..

/-- Flat and nested coupon noise contexts reindex. -/
@[implicit_reducible] def fileNoise :
    (file b).ticket.noise.ctx.Reindex
      (Coupon.pi fun j => (b j).ticket).noise.ctx where
  a := {
    toFun u := ⟨u.1.1,⟨u.1.2,u.2⟩⟩
    invFun v := ⟨⟨v.1,v.2.1⟩,v.2.2⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  b := {
    toFun u t j k := u t ⟨j,k⟩
    invFun v t i := v t i.1 i.2
    left_inv _ := rfl
    right_inv _ := rfl }
  ha _ := rfl
  hb _ _ := rfl

theorem file_saw (t) :
    ((file b).ticket.saw P.supply (file b).target t).Same
      ((Coupon.pi fun j => (b j).ticket).saw P.supply (.pi fun j => (b j).target) t) := by
  let r : (file b).target.ctx.Reindex (Bundle.pi fun j => (b j).target).ctx :=
    Bundle.turnView ..
  refine Block.Same.tap (r.prod ((fileNoise b).map P.supply)) 1 ((file b).ticket.see t)
    ((Coupon.pi fun j => (b j).ticket).see t) ?_
  intro u v
  exact ⟨fun h => funext fun x => funext fun j => funext fun k => congrFun (congrFun h x) ⟨j,k⟩,
    fun h => funext fun x => funext fun k => congrFun (congrFun (congrFun h x) k.1) k.2⟩

variable {w : P.Wallet}

theorem file_ask (hw : Sound E w) (has : w.Has (file b).target.slots) :
    (file b).ticket.ask P.supply w.q (file b).target ≤
      ∑ j, (b j).ticket.ask P.supply w.q (b j).target := by
  refine le_trans ?_ (hw.ask_pi _ _ has)
  rw [Coupon.ask_eq,Coupon.ask_eq]
  exact (Finset.expect_congr rfl (fun t _ => (file_saw b t).cost hw.invariant)).le

/-- Claim superadditive on merging by ask subadditivity. -/
theorem file_claim (hw : Sound E w) (has : w.Has (file b).target.slots) :
    ∑ j, (b j).claim w ≤ (file b).claim w := by
  unfold claim
  rw [file_S]
  simp only [← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum]
  have r : wr (file b).target = ∑ j, wr (b j).target := wr_pi _
  have e : we (file b).target = ∑ j, we (b j).target := we_pi _
  rw [file_fee,r,e]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := P.s.L
   let q3 := ∑ i, Coupon.ask (ticket (b i)) (supply P) w.q (b i).target
   let q4 := 1 + Scale.disc P.s
   let q5 := ∑ j, wr (b j).target
   let q6 := ∑ j, we (b j).target
   let q7 := Coupon.ask (ticket (file b)) (supply P) w.q (file b).target
   let q8 := ∑ x, ∑ i, ((b x).coupons.slot i).S
   let q9 := ∑ j, fee (b j)
   let q10 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q11 := RankCircuits.Cash.Proof.pre q7 1 RankCircuits.Cash.Proof.eps
   have q12 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q13 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q7) q12
   let q14 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
   have q15 := @RankCircuits.Cash.Proof.ajs ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q14) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
   have q16 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q3) q13 q15
   have q17 := @RankCircuits.Cash.Proof.certify _ q10 RankCircuits.Cash.Proof.Kind.ge _ _ _ q16 (file_ask _ hw has)
   have q18 := Grains.Proof.pos (⟨2, 0, 0⟩) _ Grains.Proof.eps_pos rfl
   have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q11) (@Eq.refl Bool true)
   have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q14) (@Eq.refl Bool true)
   have q21 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q11) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q14)
   have q22 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q19 q20 q21
   have q23 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q17 q18 q22
   have q24 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q25 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q24
   have q26 := Grains.Proof.lower _ _ _ q25 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q27 := Grains.Proof.lower _ _ _ q26 (@Grains.Proof.head _ q2 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q28 := Grains.Proof.pre_pos _ 1 _ q27 Grains.Proof.eps_pos
   let q29 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
   have q30 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q29)
   have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 (@Eq.refl Bool true)
   let q32 := RankCircuits.Cash.Proof.pre q6 1 RankCircuits.Cash.Proof.eps
   have q33 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q32)
   have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q33 (@Eq.refl Bool true)
   let q35 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 q29)
   let q36 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 q32)
   have q37 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q31 q34 (@RankCircuits.Cash.Proof.aj ℝ q10 q35 q36)
   have q38 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q39 := @RankCircuits.Cash.Proof.normNeg ℝ _ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q32) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q32) (@RankCircuits.Cash.Proof.normAtom ℝ q10 q6) q38
   have q40 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q29) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q32)
   have q41 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q5) q39 q40
   have q42 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q2) q41 q37
   have q43 := @RankCircuits.Cash.Proof.epsL ℝ q10 (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)
   have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q43 rfl
   have q45 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q10 2) (@RankCircuits.Cash.Proof.normAtom ℝ q10 q2) q44
   have q46 := @RankCircuits.Cash.Proof.preL ℝ _ q2 RankCircuits.Cash.Proof.eps q14 q14 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q14)
   have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q46 (@Eq.refl Bool true)
   have q48 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q45 (@RankCircuits.Cash.Proof.normAtom ℝ q10 q3) q47
   let q49 := RankCircuits.Cash.Proof.pre q2 1 q14
   have q50 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q49 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q51 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q42 (RankCircuits.Cash.Proof.normNeg _ _ _ q48 q50) (@RankCircuits.Cash.Proof.left1 ℝ _ q35 q36 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q36 _) (@RankCircuits.Cash.Proof.aj ℝ _ q35 _))
   let q52 := RankCircuits.Cash.Proof.pre q8 1 RankCircuits.Cash.Proof.eps
   have q53 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q54 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q8) q53
   let q55 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q49
   let q56 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q52
   let q57 := RankCircuits.Cash.Proof.node q56 q55
   have q58 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q10 q55 q56) (@RankCircuits.Cash.Proof.aj ℝ q10 q36 q57)
   let q59 := RankCircuits.Cash.Proof.node q36 q57
   have q60 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q58 (@RankCircuits.Cash.Proof.aj ℝ q10 q35 q59)
   have q61 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q51 q54 q60
   have q62 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 (RankCircuits.Cash.Proof.pre q9 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q63 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q9) q62
   let q64 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q9 1 RankCircuits.Cash.Proof.eps)
   have q65 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q64 q35) q59
   have q66 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q10 q35 q64) q65
   have q67 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q61 q63 q66
   let q68 := q4⁻¹
   let q69 := RankCircuits.Cash.Proof.pre q68 1 RankCircuits.Cash.Proof.eps
   have q70 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q69)
   have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q70) (@Eq.refl Bool true)
   have q72 := RankCircuits.Cash.Proof.preL q9 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q69)
   have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q72 (@Eq.refl Bool true)
   let q74 := RankCircuits.Cash.Proof.pre q9 1 q69
   let q75 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q74
   let q76 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q5 1 q69)
   let q77 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q76
   have q78 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q73 q71 (@RankCircuits.Cash.Proof.aj ℝ q10 q75 q77)
   have q79 := RankCircuits.Cash.Proof.preL q8 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q69)
   have q80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q79 (@Eq.refl Bool true)
   have q81 := RankCircuits.Cash.Proof.preR q68 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q14)
   let q82 := RankCircuits.Cash.Proof.pre q68 1 q14
   have q83 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q14 q69 q82 1 q81
   have q84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q83 (@Eq.refl Bool true)
   let q85 := RankCircuits.Cash.Proof.pre q8 1 q69
   let q86 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q85
   let q87 := RankCircuits.Cash.Proof.pre q2 1 q82
   let q88 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q87
   have q89 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q80 q84 (@RankCircuits.Cash.Proof.ajs ℝ q10 q86 q88)
   have q90 := RankCircuits.Cash.Proof.preL q6 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q69)
   have q91 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q32 q69 (RankCircuits.Cash.Proof.pre q6 1 q69) 1 q90
   have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q91 (@Eq.refl Bool true)
   let q93 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q6 1 q69)
   have q94 := @RankCircuits.Cash.Proof.ajs ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q93) (RankCircuits.Cash.Proof.node q88 q86)
   have q95 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q92 q89 q94
   have q96 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q78 q95 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q97 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q67 (@RankCircuits.Cash.Proof.normAtom ℝ q10 q68) q96
   have q98 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ _ _ q4) q97
   have q99 := @RankCircuits.Cash.Proof.preL ℝ _ q2 RankCircuits.Cash.Proof.eps q11 q11 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q11)
   have q100 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q99 (@Eq.refl Bool true)
   have q101 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q45 (@RankCircuits.Cash.Proof.normAtom ℝ q10 q7) q100
   let q102 := RankCircuits.Cash.Proof.pre q2 1 q11
   have q103 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q102 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q104 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normMul ℝ _ q2 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q2) q41 q37) (RankCircuits.Cash.Proof.normNeg _ _ _ q101 q103)
     (@RankCircuits.Cash.Proof.left0 ℝ _ q35 q36 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q35 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q36))
   have q105 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q104 q54 (@RankCircuits.Cash.Proof.left1 ℝ _ _ q36 q56 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q36 q56) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q106 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q105 q63 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ q64 _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ q35 q64 _ _ (@RankCircuits.Cash.Proof.ajs ℝ q10 q35 q64)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q107 := RankCircuits.Cash.Proof.preL q7 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q69)
   have q108 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q11 q69 (RankCircuits.Cash.Proof.pre q7 1 q69) 1 q107
   have q109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q108 (@Eq.refl Bool true)
   let q110 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q7 1 q69)
   let q111 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q110
   have q112 := @RankCircuits.Cash.Proof.aj ℝ q10 q111 (RankCircuits.Cash.Proof.node q75 q77)
   have q113 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q109 q78 q112
   have q114 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q113 (@RankCircuits.Cash.Proof.mulL ℝ _ q36 q56 _ _ q86 _ q92 q80 (@RankCircuits.Cash.Proof.ajs ℝ _ _ q86)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q115 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q106 (@RankCircuits.Cash.Proof.normAtom ℝ q10 q68) q114
   have q116 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ _ _ q4) q115
   have q117 := @RankCircuits.Cash.Proof.azl ℝ q10 RankCircuits.Cash.Proof.z
   have q118 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q110 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q119 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q74 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q120 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q76 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q121 := @RankCircuits.Cash.Proof.both ℝ _ q75 q77 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q74) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q76) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q119 q120 q117
   have q122 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q118 q121 q117
   have q123 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q85 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q124 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q93 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q125 := @RankCircuits.Cash.Proof.both ℝ _ q86 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q93) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q85) (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 0⟩ q93) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q123 q124 q117
   have q126 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q122 q125 q117
   let q127 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q110
   have q128 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q121 (@RankCircuits.Cash.Proof.azr ℝ q10 q127)
   have q129 := @RankCircuits.Cash.Proof.left1 ℝ _ q88 q86 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q85) RankCircuits.Cash.Proof.z q88 q123 (@RankCircuits.Cash.Proof.azr ℝ q10 q88)
   have q130 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q129 q124 (@RankCircuits.Cash.Proof.azr ℝ q10 q88)
   have q131 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q128 q130 (@RankCircuits.Cash.Proof.aj ℝ q10 q127 q88)
   have q132 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q98 (RankCircuits.Cash.Proof.normNeg _ _ _ q116 q126) q131
   let q135 : ℝ := Nat.cast P.s.l
   let q136 := q135⁻¹
   let q137 := RankCircuits.Cash.Proof.pre q136 1 RankCircuits.Cash.Proof.eps
   have q138 := Grains.Proof.pre_pos _ 1 _ q26 Grains.Proof.eps_pos
   let q139 := RankCircuits.Cash.Proof.pre q135 1 RankCircuits.Cash.Proof.eps
   have q140 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q10 q139) rfl
   have q141 := RankCircuits.Cash.Proof.preR q135 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q137)
   have q142 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q141 rfl
   let q143 := RankCircuits.Cash.Proof.pre q135 1 q137
   have q144 := @RankCircuits.Cash.Proof.ajs ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q139) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q143)
   have q145 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q140 q142 q144
   have q147 := RankCircuits.Cash.Proof.preL q135 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q137)
   have q148 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q147 rfl
   let q149 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q143
   have q150 := @RankCircuits.Cash.Proof.ajs ℝ q10 q149 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q151 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q135) (@RankCircuits.Cash.Proof.normAtom ℝ q10 q136) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q138 rfl) q148 q150
   have q152 := @RankCircuits.Cash.Proof.epsL ℝ q10 RankCircuits.Cash.Proof.eps
   have q153 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q152 rfl
   have q154 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q143) (@Eq.refl Bool true)
   have q155 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q149
   have q156 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q149 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q149 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q149) q153 q154 q155
   have q158 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
   have q159 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q158 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q138 rfl) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q160 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q161 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q139 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q162 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q160 q161 q117
   have q164 := fun (q134 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q137))) =>
     have q146 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q134 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q138 rfl) q145 :); have q157 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q146
     (RankCircuits.Cash.Proof.heqMul _ _ _ q151 q156) (@RankCircuits.Cash.Proof.right1 ℝ _ _ q149 _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ q149 _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q143 _ _ (@Eq.refl Bool true))
     (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q163 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q157 q159 q162 :);
     (RankCircuits.Cash.Proof.hfalse q163 :)
   have q165 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q166 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q137 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q167 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q165 q166 q117
   have q168 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q110) (@Eq.refl Bool true)
   have q169 := @RankCircuits.Cash.Proof.preR ℝ _ q136 q69 RankCircuits.Cash.Proof.eps q69 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q69)
   let q170 := RankCircuits.Cash.Proof.pre q136 1 q69
   have q171 := @RankCircuits.Cash.Proof.preL ℝ _ q7 q69 q137 q170 1 q169
   have q172 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q171) rfl
   let q173 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q7 1 q170)
   have q174 := @RankCircuits.Cash.Proof.aj ℝ q10 q127 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q173)
   have q175 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q168 q172 q174
   have q176 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q87) (@Eq.refl Bool true)
   have q177 := @RankCircuits.Cash.Proof.preR ℝ _ q136 q82 RankCircuits.Cash.Proof.eps q82 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q82)
   have q178 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q82 q137 (RankCircuits.Cash.Proof.pre q136 1 q82) 1 q177
   have q179 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q178 (@Eq.refl Bool true)
   let q180 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q136 1 q82)
   have q181 := @RankCircuits.Cash.Proof.ajs ℝ q10 q88 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q180)
   have q182 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q176 q179 q181
   have q183 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q175 q182 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q185 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q10) (@RankCircuits.Cash.Proof.normAtom ℝ q10 q136) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q186 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q10 q69) rfl
   have q187 := RankCircuits.Cash.Proof.preL q136 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q69)
   have q188 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q187 (@Eq.refl Bool true)
   let q189 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q69
   let q190 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q170
   have q191 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q186 q188 (@RankCircuits.Cash.Proof.ajs ℝ q10 q189 q190)
   have q192 := @RankCircuits.Cash.Proof.ajs ℝ q10 (RankCircuits.Cash.Proof.node q190 q189) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q193 := Grains.Proof.invert _ _ _ _ _ q185 (@RankCircuits.Cash.Proof.normAtom ℝ q10 q68) (Grains.Proof.of_neg_false _ _ q167 q164) q191 q192
   have q194 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q10 q102) (@Eq.refl Bool true)
   have q195 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q170 RankCircuits.Cash.Proof.eps q170 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q170)
   have q196 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q170 q11 (RankCircuits.Cash.Proof.pre q7 1 q170) 1 q195
   have q197 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q196 (@Eq.refl Bool true)
   have q198 := RankCircuits.Cash.Proof.preR q7 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q69)
   have q199 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q69 q11 (RankCircuits.Cash.Proof.pre q7 1 q69) 1 q198
   have q200 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q199 (@Eq.refl Bool true)
   let q201 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q173
   have q202 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q197 q200 (@RankCircuits.Cash.Proof.ajs ℝ q10 q201 q111)
   let q203 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q102
   have q204 := @RankCircuits.Cash.Proof.ajs ℝ q10 q203 (RankCircuits.Cash.Proof.node q111 q201)
   have q205 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q194 q202 q204
   have q206 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q10 q49) (@Eq.refl Bool true)
   have q207 := RankCircuits.Cash.Proof.preL q68 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q14)
   have q208 := @RankCircuits.Cash.Proof.preL ℝ _ q136 q69 q14 q82 1 q207
   have q209 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q170 q14 (RankCircuits.Cash.Proof.pre q136 1 q82) 1 q208
   have q210 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q209 (@Eq.refl Bool true)
   have q211 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q207) rfl
   let q212 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q180
   let q213 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q87
   have q214 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q210 q211 (@RankCircuits.Cash.Proof.aj ℝ q10 q212 q213)
   have q215 := @RankCircuits.Cash.Proof.ajs ℝ q10 q55 (RankCircuits.Cash.Proof.node q212 q213)
   have q216 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q206 q214 q215
   have q217 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q205 q216 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q218 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q110 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q219 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q173 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q220 := @RankCircuits.Cash.Proof.both ℝ _ q127 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q173) q111 q201 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q218 q219 q117
   have q221 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q220 (@RankCircuits.Cash.Proof.azl ℝ q10 q203)
   have q222 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q180 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q223 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q87 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q224 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q180) q88 q212 q213 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q222 q223 q117
   have q225 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q224 (@RankCircuits.Cash.Proof.azl ℝ q10 q55)
   have q226 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q221 q225 (@RankCircuits.Cash.Proof.aj ℝ q10 q203 q55)
   have q228 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q99 rfl
   have q229 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q46 rfl
   have q230 := @RankCircuits.Cash.Proof.mulR ℝ _ (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q11) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q14) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
     (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)) q203 q55 (RankCircuits.Cash.Proof.node q203 q55) q228 q229 (@RankCircuits.Cash.Proof.aj ℝ q10 q203 q55)
   have q233 := fun (q1 : ¬(q2 * (∑ x, wr (b x).target - ∑ x, we (b x).target) - 2 * q2 * q3 - ∑ x, ∑ i, ((b x).coupons.slot i).S - ∑ x, fee (b x)) / q4 ≤ (q2 * (q5 - q6) - 2 * q2 * q7 - q8 - q9) / q4) =>
     have q133 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q132 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q184 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q133
     (Grains.Proof.of_neg_false _ _ q167 q164) q183 :); have q227 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q184 (RankCircuits.Cash.Proof.heqMul _ _ _ q193 q217) q226 :);
     have q231 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q28 rfl) q227 q230 :); have q232 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q23 q231
     (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q11 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q14 _ _ (@Eq.refl Bool true)) q117) :); (RankCircuits.Cash.Proof.hfalse q232 :)
   exact Classical.byContradiction q233)

/-- Merge two bills. -/
@[implicit_reducible] def fuse (c d : P.Bill) : P.Bill :=
  file fun j : Bool => if j then c else d

theorem fuse_length (c d : P.Bill) :
    (c.fuse d).coupons.size = c.coupons.size + d.coupons.size := by
  simp [fuse,file_length]

theorem Owned.fuse {c d : P.Bill} (a : c.Owned) (b : d.Owned) :
    (c.fuse d).Owned := by
  rintro ⟨(_|_),j⟩
  · exact b j
  · exact a j

theorem fuse_has {c d : P.Bill} (h : w.Has (c.target.slots.prod d.target.slots)) :
    w.Has (c.fuse d).target.slots := by
  apply h.of_bag
  change (SlotList.pi fun j : Bool => (if j then c else d).target.slots).bag = _
  rw [SlotList.bag_pi,SlotList.bag_prod,Fintype.sum_bool]; rfl

theorem fuse_claim (c d : P.Bill) (hw : Sound E w)
    (h : w.Has (c.target.slots.prod d.target.slots)) :
    c.claim w + d.claim w ≤ (c.fuse d).claim w :=
  le_trans (by rw [Fintype.sum_bool]; exact le_rfl) (file_claim _ hw (fuse_has h))

end Bill

/-- Add bill to dormant bill: potential drops by at least added claim less length charge. -/
theorem State.Safe.file {x : State W} (h : x.Safe) (c : P.Bill) (owner : c.Owned)
    (has : x.w.Has (c.target.slots.prod x.bill.target.slots))
    (size : (c.coupons.size : ℝ) ≤ P.s.H / 2) :
    ∃ y : State W, y.w = x.w ∧
      y.pot ≤ x.pot - c.claim x.w + c.coupons.size / (P.s.T : ℝ)^300 := by
  refine ⟨⟨x.w,x.good,x.ink,c.fuse x.bill,
    by rw [Bill.fuse_length]; (set_option backward.isDefEq.respectTransparency false in
                               let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                               have q3 := @RankCircuits.Cash.Rules.castNatAdd ℝ q2 (SlotList.size c.coupons) (SlotList.size x.bill.coupons)
                               have q4 := Eq.trans q3 (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                               have q5 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Scale.H P.s)
                               have q6 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Scale.H P.s) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q7 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size x.bill.coupons)) 1 RankCircuits.Cash.Proof.eps))
                                 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Scale.H P.s) 1 RankCircuits.Cash.Proof.eps))
                               have q8 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size c.coupons)) 1 RankCircuits.Cash.Proof.eps))
                                 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size x.bill.coupons)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf
                                 ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Scale.H P.s) 1 RankCircuits.Cash.Proof.eps)))
                               have q9 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ q4 (RankCircuits.Cash.Proof.normNeg _ _ _ q5 q6) (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q7 q8)
                               have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                               have q12 := @RankCircuits.Cash.Rules.div_rule ℝ q2 (Scale.H P.s) 2
                               have q13 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                               have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q13 rfl
                               have q15 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 2) q14
                               have q16 := @RankCircuits.Cash.Proof.epsR ℝ q2 (RankCircuits.Cash.Proof.pre (Scale.H P.s) 1 RankCircuits.Cash.Proof.eps)
                               have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q16 rfl
                               have q18 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q5 q15 q17
                               have q19 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (SlotList.size c.coupons))
                               have q20 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size c.coupons)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q21 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ (RankCircuits.Cash.Proof.pre (Scale.H P.s) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size c.coupons)) 1 RankCircuits.Cash.Proof.eps))
                               have q22 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q12 q18) (RankCircuits.Cash.Proof.normNeg _ _ _ q19 q20) q21
                               have q23 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q22 size
                               have q24 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Scale.H P.s) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                               have q25 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size x.bill.coupons)) 1 RankCircuits.Cash.Proof.eps))
                                 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ (RankCircuits.Cash.Proof.pre (Scale.H P.s) 1 RankCircuits.Cash.Proof.eps))
                               have q26 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast
                                 (SlotList.size x.bill.coupons)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ (RankCircuits.Cash.Proof.pre (Scale.H P.s) 1 RankCircuits.Cash.Proof.eps)))
                               have q27 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q20 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q24 q25) q26
                               have q29 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (SlotList.size x.bill.coupons))
                               have q30 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size x.bill.coupons)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q31 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ (RankCircuits.Cash.Proof.pre (Scale.H P.s) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size x.bill.coupons)) 1 RankCircuits.Cash.Proof.eps))
                               have q32 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q12 q18) (RankCircuits.Cash.Proof.normNeg _ _ _ q29 q30) q31
                               have q33 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q32 (length h)
                               have q35 := fun (q1 : ¬Nat.cast (SlotList.size c.coupons + SlotList.size x.bill.coupons) ≤ Scale.H P.s) => have q10 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q9
                                 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q28 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q10 q23 q27 :); have q34 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q28 q33
                                 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q30 (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q34 :)
                               exact Classical.byContradiction q35),owner.fuse x.owned,Bill.fuse_has has⟩,rfl,?_⟩
  simp only [State.pot,Bill.fuse_length]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := x.w.spent
   let q3 := Bill.claim (Bill.fuse c x.bill) x.w
   let q4 := x.w.ink
   let q5 := SlotList.size c.coupons
   let q6 := SlotList.size x.bill.coupons
   let q7 : ℝ := Nat.cast (Scale.T P.s) ^ 300
   let q8 := Bill.claim x.bill x.w
   let q9 : ℝ := Nat.cast q6
   let q10 : ℝ := Nat.cast q5
   let q11 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q12 := Eq.trans (@RankCircuits.Cash.Rules.castNatAdd ℝ q11 q5 q6) (@RankCircuits.Cash.Proof.normAdd ℝ _ q10 q9 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q10) (@RankCircuits.Cash.Proof.normAtom ℝ _ q9)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q13 := RankCircuits.Cash.Proof.pre q10 1 RankCircuits.Cash.Proof.eps
   let q14 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q13
   have q15 := @RankCircuits.Cash.Proof.ajs ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps)) q14
   have q16 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.node q14 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
     (RankCircuits.Cash.Proof.pre q9 1 RankCircuits.Cash.Proof.eps))
   have q17 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q4) q12 (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q15 q16)
   let q18 := q7⁻¹
   have q19 := @RankCircuits.Cash.Proof.preR ℝ _ q18 q13 RankCircuits.Cash.Proof.eps q13 1 (@RankCircuits.Cash.Proof.epsR ℝ q11 q13)
   have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 (@Eq.refl Bool true)
   let q21 := RankCircuits.Cash.Proof.pre q18 1 RankCircuits.Cash.Proof.eps
   have q22 := RankCircuits.Cash.Proof.preL q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q11 q21)
   have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 (@Eq.refl Bool true)
   let q24 := RankCircuits.Cash.Proof.pre q18 1 q13
   let q25 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q24
   let q26 := RankCircuits.Cash.Proof.pre q4 1 q21
   let q27 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q26
   have q28 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q20 q23 (@RankCircuits.Cash.Proof.aj ℝ q11 q25 q27)
   have q29 := RankCircuits.Cash.Proof.preL q9 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q11 q21)
   have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 (@Eq.refl Bool true)
   let q31 := RankCircuits.Cash.Proof.node q25 q27
   let q32 := RankCircuits.Cash.Proof.pre q9 1 q21
   let q33 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q32
   have q34 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q28 q30 (@RankCircuits.Cash.Proof.aj ℝ q11 q31 q33)
   have q35 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q17 (@RankCircuits.Cash.Proof.normAtom ℝ _ _) q34
   have q36 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ _ _ q7) q35
   let q37 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
   have q38 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q39 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q3) q38
   let q40 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)
   let q41 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q37
   have q42 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q2) q39 (@RankCircuits.Cash.Proof.aj ℝ q11 q40 q41)
   have q43 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.node q31 q40) (RankCircuits.Cash.Proof.node q33 q41)
   have q44 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q11 q40 q31) (@RankCircuits.Cash.Proof.ajs ℝ q11 q41 q33) q43
   have q45 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q42 q36 q44
   have q46 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ _ _ q7) (@RankCircuits.Cash.Proof.normMul ℝ _ _ q18 _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ q4 q9 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q4)
     (@RankCircuits.Cash.Proof.normAtom ℝ _ q9) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.normAtom ℝ _ q18) (@RankCircuits.Cash.Proof.mulL ℝ _ _ _ _ q27 q33 _ q23 q30 (@RankCircuits.Cash.Proof.aj ℝ _ q27 q33)))
   let q47 := RankCircuits.Cash.Proof.pre q8 1 RankCircuits.Cash.Proof.eps
   have q48 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q49 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q8) q48
   let q50 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q47
   have q51 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q2) q49 (@RankCircuits.Cash.Proof.aj ℝ q11 q40 q50)
   let q52 := RankCircuits.Cash.Proof.node q50 q33
   have q53 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.node q27 q40) q52
   have q54 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q11 q40 q27) (@RankCircuits.Cash.Proof.aj ℝ q11 q50 q33) q53
   have q55 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q51 q46 q54
   have q56 := @RankCircuits.Cash.Proof.normAtom ℝ q11 (Bill.claim c x.w)
   let q57 := RankCircuits.Cash.Proof.pre (Bill.claim c x.w) 1 RankCircuits.Cash.Proof.eps
   have q58 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q59 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q57
   let q60 := RankCircuits.Cash.Proof.node q59 q27
   have q61 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q11 q27 q59) (@RankCircuits.Cash.Proof.aj ℝ q11 q60 q40)
   have q62 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.node q60 q40) q52
   have q63 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q55 (RankCircuits.Cash.Proof.normNeg _ _ _ q56 q58) (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q61 q62)
   let q64 := RankCircuits.Cash.Proof.node q25 q59
   have q65 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q11 q59 q25) (@RankCircuits.Cash.Proof.aj ℝ q11 q64 q27)
   let q66 := RankCircuits.Cash.Proof.node q64 q27
   have q67 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q65 (@RankCircuits.Cash.Proof.aj ℝ q11 q66 q40)
   have q68 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.node q66 q40) q52
   have q69 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q63 (@Eq.trans ℝ _ _ q25 (@RankCircuits.Cash.Rules.div_rule ℝ _ q10 q7) (@RankCircuits.Cash.Proof.normMul ℝ _ q10 q18 q14 _ q25 (@RankCircuits.Cash.Proof.normAtom ℝ _ q10)
     (@RankCircuits.Cash.Proof.normAtom ℝ _ q18) q20)) (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q67 q68)
   have q70 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q71 := @RankCircuits.Cash.Proof.azl ℝ q11 RankCircuits.Cash.Proof.z
   have q72 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q73 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q74 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q57 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q75 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q57
   have q76 := @RankCircuits.Cash.Proof.both ℝ _ q25 q59 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q24) q75 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q73 q74 q71
   have q77 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q76 q72 q71
   have q78 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q77 q70 q71
   have q79 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q80 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q81 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q47
   have q82 := @RankCircuits.Cash.Proof.both ℝ _ q50 q33 q81 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q32) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q79 q80 q71
   have q83 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q78 q82 q71
   have q84 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q24) q75 q25 RankCircuits.Cash.Proof.z q75 q73 (@RankCircuits.Cash.Proof.azl ℝ q11 q75)
   have q85 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q84 q72 (@RankCircuits.Cash.Proof.azr ℝ q11 q75)
   have q86 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q85 q70 (@RankCircuits.Cash.Proof.azr ℝ q11 q75)
   have q87 := @RankCircuits.Cash.Proof.right1 ℝ _ q81 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q32) q33 RankCircuits.Cash.Proof.z q81 q80 (@RankCircuits.Cash.Proof.azr ℝ q11 q81)
   have q88 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q87 (@RankCircuits.Cash.Proof.aj ℝ q11 q81 q41)
   have q89 := @RankCircuits.Cash.Proof.aj ℝ q11 q75 (RankCircuits.Cash.Proof.node q81 q41)
   have q90 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q86 q88 q89
   have q91 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q45 (RankCircuits.Cash.Proof.normNeg _ _ _ q69 q83) q90
   have q93 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q3) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ q8 q75 q81 _ q56
     (@RankCircuits.Cash.Proof.normAtom ℝ q11 q8) (@RankCircuits.Cash.Proof.aj ℝ _ q75 q81)) (@RankCircuits.Cash.Proof.both ℝ _ q75 q81 q59 q50 _ _ _ q58 q48 q71)) (@RankCircuits.Cash.Proof.right1 ℝ _ q59 q50 _ _ _
     (@RankCircuits.Cash.Proof.ajs ℝ _ _ q50) (@RankCircuits.Cash.Proof.aj ℝ _ q59 _))
   have q94 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q93 (Bill.fuse_claim _ _ (@sound P E W x) has)
   have q96 := fun (q1 : ¬q2 - q3 + (q4 + Nat.cast (q5 + q6)) / q7 ≤ q2 - q8 + (q4 + q9) / q7 - Bill.claim c x.w + q10 / q7) => have q92 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q91
     (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q95 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q92 q94 (@RankCircuits.Cash.Proof.both ℝ _ q75 _ q59 _ _ _ _ q58 (@RankCircuits.Cash.Proof.both ℝ _ q81 q41 q50 _ _ _ _ q48
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q37 _ _ (@Eq.refl Bool true)) q71) q71) :); (RankCircuits.Cash.Proof.hfalse q95 :)
   exact Classical.byContradiction q96)

end OAI.NumberTheory.EllipticRank.Inv.Palette
